-- Prove2me | solution 1 for PI.WHw.closure_eq_nabla
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:09.147463+00:00
-- url     : https://prove2.me/submissions/9f0b80d7-1a9a-4a79-b783-ac5611e7fa13

import Definitions.hex_7a.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ClosedEqNablaC
import Definitions.hex_be.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_BCRowGenMonomial
import Definitions.hex_4f.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ConstructionB
import Theorems.hex_39.hex_ea.Thm_PI_WHw_bC_fd
import Theorems.hex_01.hex_f5.Thm_PI_WHw_bC_smul_left
import Theorems.hex_c3.hex_9a.Thm_PI_WHw_bC_smul_right
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_77.hex_c2.Thm_Formalism_GradedWeylDivisibility_hwLine
import Theorems.hex_9f.hex_f0.Thm_Formalism_GradedWeylDivisibility_lfockq_adjC
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c7.hex_22.Thm_PI_WHw_bC_exists_killed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
namespace PI.WHw
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.REAL MvPolynomial
private theorem fockF_eq_sum_of_support_subset_of_type {σ : Type} (f g : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ))
    (hS : f.support ⊆ S) :
    fockF f g = ∑ m ∈ S, f.coeff m * star (g.coeff m) * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℂ) := by
  unfold fockF
  apply Finset.sum_subset hS
  intro m _ hm
  have h1 : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
  rw [h1, zero_mul, zero_mul]
private theorem fockF_add_left_highest_weight_irreducible {σ : Type} (f f' g : MvPolynomial σ ℂ) :
    fockF (f + f') g = fockF f g + fockF f' g := by
  classical
  rw [fockF_eq_sum_of_support_subset_of_type (f + f') g (f.support ∪ f'.support) MvPolynomial.support_add,
    fockF_eq_sum_of_support_subset_of_type f g (f.support ∪ f'.support) Finset.subset_union_left,
    fockF_eq_sum_of_support_subset_of_type f' g (f.support ∪ f'.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_add]
  ring
private theorem fockF_add_right_highest_weight_irreducible {σ : Type} (f g g' : MvPolynomial σ ℂ) :
    fockF f (g + g') = fockF f g + fockF f g' := by
  unfold fockF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_add, star_add]
  ring
end PI.WHw
end
end

set_option autoImplicit false
noncomputable section
open PI PI.WHw
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.REAL MvPolynomial
namespace PI.WHw
theorem _root_.solution : ClosedEqNablaC := by
  intro r n hn ν hν M hMle hM hhw
  by_contra hne
  have hlt : M < dualWeyl ℂ r n ν := lt_of_le_of_ne hMle hne
  haveI := bC_fd r n ν
  haveI : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMle
  let bM := Module.finBasis ℂ M
  let L : dualWeyl ℂ r n ν →ₗ[ℂ] (Fin (Module.finrank ℂ M) → ℂ) :=
    { toFun := fun g i => star (fockF ((bM i : M) : MvPolynomial (Fin r × Fin n) ℂ)
        (g : MvPolynomial (Fin r × Fin n) ℂ))
      map_add' := by
        intro g g'
        funext i
        simp [fockF_add_right_highest_weight_irreducible, star_add]
      map_smul' := by
        intro c g
        funext i
        simp [bC_smul_right, star_mul'] }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hr1 : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ M := by
    calc Module.finrank ℂ (LinearMap.range L)
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ M) → ℂ) := Submodule.finrank_le _
      _ = Module.finrank ℂ M := by simp
  have hMW : Module.finrank ℂ M < Module.finrank ℂ (dualWeyl ℂ r n ν) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hker : 0 < Module.finrank ℂ (LinearMap.ker L) := by omega
  obtain ⟨⟨g, hgker⟩, hg0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  have hperp : ∀ f ∈ M, fockF f (g : MvPolynomial (Fin r × Fin n) ℂ) = 0 := by
    let N : Submodule ℂ (MvPolynomial (Fin r × Fin n) ℂ) :=
      { carrier := {f | fockF f (g : MvPolynomial (Fin r × Fin n) ℂ) = 0}
        add_mem' := by
          intro a b ha hb
          show fockF (a + b) _ = 0
          rw [fockF_add_left_highest_weight_irreducible, show fockF a _ = 0 from ha, show fockF b _ = 0 from hb, add_zero]
        zero_mem' := by
          show fockF 0 _ = 0
          simp [fockF]
        smul_mem' := by
          intro c a ha
          show fockF (c • a) _ = 0
          rw [bC_smul_left, show fockF a _ = 0 from ha, mul_zero] }
    intro f hf
    have hsp := bM.sum_repr ⟨f, hf⟩
    have hf' : f = ∑ i, (bM.repr ⟨f, hf⟩ i) • ((bM i : M) : MvPolynomial (Fin r × Fin n) ℂ) := by
      have h2 := congrArg Subtype.val hsp
      rw [Submodule.coe_sum] at h2
      simpa using h2.symm
    have hfN : f ∈ N := by
      rw [hf']
      refine N.sum_mem (fun i _ => N.smul_mem _ ?_)
      have hi := congrFun (LinearMap.mem_ker.mp hgker) i
      show fockF ((bM i : M) : MvPolynomial (Fin r × Fin n) ℂ) (g : MvPolynomial (Fin r × Fin n) ℂ) = 0
      simpa [L] using hi
    exact hfN
  let P : Submodule ℂ (MvPolynomial (Fin r × Fin n) ℂ) :=
    { carrier := {h | h ∈ dualWeyl ℂ r n ν ∧ ∀ f ∈ M, fockF f h = 0}
      add_mem' := by
        intro a b ha hb
        exact ⟨(dualWeyl ℂ r n ν).add_mem ha.1 hb.1, fun f hf => by
          rw [fockF_add_right_highest_weight_irreducible, ha.2 f hf, hb.2 f hf, add_zero]⟩
      zero_mem' := ⟨(dualWeyl ℂ r n ν).zero_mem, fun f _ => by simp [fockF]⟩
      smul_mem' := by
        intro c a ha
        exact ⟨(dualWeyl ℂ r n ν).smul_mem c ha.1, fun f hf => by
          rw [bC_smul_right, ha.2 f hf, mul_zero]⟩ }
  have memP : ∀ h, h ∈ P ↔ (h ∈ dualWeyl ℂ r n ν ∧ ∀ f ∈ M, fockF f h = 0) := fun h => Iff.rfl
  have hgP : ((g : dualWeyl ℂ r n ν) : MvPolynomial (Fin r × Fin n) ℂ) ∈ P := (memP _).mpr ⟨g.2, hperp⟩
  have hPne : P ≠ ⊥ := by
    intro hP
    rw [hP, Submodule.mem_bot] at hgP
    exact hg0 (Subtype.ext (Subtype.ext hgP))
  have hPclosed : RowDivClosed P := by
    intro a b k h hh
    have hh' := (memP h).mp hh
    refine (memP _).mpr ⟨rowDivStable ℂ r n ν a b k h hh'.1, fun f hf => ?_⟩
    rw [← lfockq_adjC b a k f h]
    exact hh'.2 _ (hM b a k f hf)
  obtain ⟨v, hvP, hv0, hkill⟩ := bC_exists_killed P hPclosed hPne
  have hvP' := (memP v).mp hvP
  obtain ⟨c, hc⟩ := hwLine ℂ r n hn ν hν v hvP'.1 hkill
  have hvM : v ∈ M := by
    rw [hc]
    exact M.smul_mem c hhw
  have h0 := hvP'.2 v hvM
  have hpos := (fockPos _ v hv0).1
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos
end PI.WHw
