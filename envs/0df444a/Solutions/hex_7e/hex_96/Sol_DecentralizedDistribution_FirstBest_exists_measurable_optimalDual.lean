-- Prove2me | solution 1 for DecentralizedDistribution.FirstBest.exists_measurable_optimalDual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:55.660821+00:00
-- url     : https://prove2.me/submissions/9ee7191f-645c-445e-a887-8570054f7cfe

import Mathlib
import Definitions.hex_23.hex_8c.Def_DecentralizedDistribution_FirstBest_System
import Definitions.hex_ff.hex_b9.Def_DecentralizedDistribution_FirstBest_DualPrices
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc

open DecentralizedDistribution.FirstBest

namespace DDSelAux

variable {N W : ℕ}

noncomputable def M (sys : System N W) : ℝ := ∑ i, ∑ n, |sys.margin i n|

lemma margin_le_M (sys : System N W) (i : Fin N ⊕ Fin W) (n : Fin N) : sys.margin i n ≤ M sys := by
  unfold M
  calc sys.margin i n ≤ |sys.margin i n| := le_abs_self _
    _ ≤ ∑ n', |sys.margin i n'| :=
        Finset.single_le_sum (f := fun n' => |sys.margin i n'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ n)
    _ ≤ ∑ i', ∑ n', |sys.margin i' n'| :=
        Finset.single_le_sum (f := fun i' => ∑ n', |sys.margin i' n'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma M_nonneg (sys : System N W) : 0 ≤ M sys :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Dual-feasible prices in the box `[0, M]`. -/
def K (sys : System N W) : Set (DualPrices N W) :=
  {p | IsDualFeasible sys p ∧ p ≤ (fun _ => M sys, fun _ => M sys, fun _ => M sys)}

lemma isClosed_feasible (sys : System N W) : IsClosed {p : DualPrices N W | IsDualFeasible sys p} := by
  simp only [IsDualFeasible, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
    (IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
    (IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
    (IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun n =>
        isClosed_le continuous_const (by fun_prop))
      (isClosed_iInter fun j => isClosed_iInter fun n =>
        isClosed_le continuous_const (by fun_prop)))))

lemma isCompact_K (sys : System N W) : IsCompact (K sys) := by
  refine (isCompact_Icc (a := (0 : DualPrices N W))
    (b := (fun _ => M sys, fun _ => M sys, fun _ => M sys))).of_isClosed_subset ?_ ?_
  · exact (isClosed_feasible sys).inter (isClosed_le continuous_id continuous_const)
  · rintro p ⟨hp, hle⟩
    refine ⟨?_, hle⟩
    exact ⟨fun j => hp.1 j, fun w => hp.2.1 w, fun n => hp.2.2.1 n⟩

/-- Truncation of dual prices at level `M`. -/
noncomputable def trunc (sys : System N W) (p : DualPrices N W) : DualPrices N W :=
  (fun j => min (p.1 j) (M sys), fun w => min (p.2.1 w) (M sys), fun n => min (p.2.2 n) (M sys))

lemma key (b m x d Mx : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hm : m ≤ Mx) (hM : 0 ≤ Mx)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (h : b * m ≤ b * x + d) :
    b * m ≤ b * min x Mx + min d Mx := by
  rcases le_total x Mx with h1 | h1 <;> rcases le_total d Mx with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact h
  · rw [min_eq_left h1, min_eq_right h2]
    have : b * m ≤ Mx := by nlinarith
    nlinarith
  · rw [min_eq_right h1, min_eq_left h2]
    nlinarith
  · rw [min_eq_right h1, min_eq_right h2]
    nlinarith

lemma trunc_mem (sys : System N W) (p : DualPrices N W) (hp : IsDualFeasible sys p) :
    trunc sys p ∈ K sys := by
  have hM := M_nonneg sys
  refine ⟨⟨fun j => le_min (hp.1 j) hM, fun w => le_min (hp.2.1 w) hM,
    fun n => le_min (hp.2.2.1 n) hM, ?_, ?_⟩, ?_⟩
  · intro j n
    exact key _ _ _ _ _ (sys.β_nonneg _ n) (sys.β_le_one _ n) (margin_le_M sys _ n) hM
      (hp.1 j) (hp.2.2.1 n) (hp.2.2.2.1 j n)
  · intro w n
    exact key _ _ _ _ _ (sys.β_nonneg _ n) (sys.β_le_one _ n) (margin_le_M sys _ n) hM
      (hp.2.1 w) (hp.2.2.1 n) (hp.2.2.2.2 w n)
  · refine ⟨fun j => min_le_right _ _, fun w => min_le_right _ _, fun n => min_le_right _ _⟩

lemma obj_trunc_le (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N)
    (p : DualPrices N W) : dualObjective Z D (trunc sys p) ≤ dualObjective Z D p := by
  unfold dualObjective trunc
  dsimp only
  gcongr with j _ w _ n _
  · exact le_max_right _ _
  · exact min_le_left _ _
  · exact Finset.sum_nonneg fun n _ => (hZ n).2 w
  · exact min_le_left _ _
  · exact le_max_right _ _
  · exact min_le_left _ _

end DDSelAux

open DDSelAux

theorem solution {N W : ℕ} (sys : System N W) (Z : Profile N W)
    (hZ : Z.Nonneg) :
    ∃ sel : Demand N → DualPrices N W, Measurable sel ∧ ∀ D, IsOptimalDual sys Z D (sel D) := by
  haveI : CompactSpace (K sys) := isCompact_iff_compactSpace.mp (isCompact_K sys)
  have hM := M_nonneg sys
  have p0mem : ((fun _ => M sys, fun _ => M sys, fun _ => 0) : DualPrices N W) ∈ K sys := by
    refine ⟨⟨fun _ => hM, fun _ => hM, fun _ => le_refl 0, ?_, ?_⟩, ?_⟩
    · intro j n
      simp only [add_zero]
      exact mul_le_mul_of_nonneg_left (margin_le_M sys _ n) (sys.β_nonneg _ n)
    · intro w n
      simp only [add_zero]
      exact mul_le_mul_of_nonneg_left (margin_le_M sys _ n) (sys.β_nonneg _ n)
    · exact ⟨fun _ => le_refl _, fun _ => le_refl _, fun _ => hM⟩
  haveI : Nonempty (K sys) := ⟨⟨_, p0mem⟩⟩
  let g : Demand N × K sys → EReal := fun x => ((-dualObjective Z x.1 x.2.val : ℝ) : EReal)
  have hg : UpperSemicontinuous g := by
    apply Continuous.upperSemicontinuous
    refine continuous_coe_real_ereal.comp ?_
    unfold dualObjective residualInv residualDem
    fun_prop
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc g hg
  refine ⟨fun D => (f D).val, measurable_subtype_coe.comp hf, fun D => ⟨(f D).2.1, ?_⟩⟩
  intro p' hp'
  have h1 : g (D, ⟨trunc sys p', trunc_mem sys p' hp'⟩) ≤ g (D, f D) := by
    rw [hfmax D]; exact le_iSup (fun y => g (D, y)) _
  simp only [g, EReal.coe_le_coe_iff] at h1
  linarith [obj_trunc_le sys Z hZ D p']
