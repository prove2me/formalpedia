-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__weak_zero_86e1164134ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:12.891458+00:00
-- url     : https://prove2.me/submissions/6a8409ca-6441-4b2e-ab72-95871db8ac2a

import Mathlib
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_ae.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHoldsStatement
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_9b.hex_d0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviShift
import Theorems.hex_33.hex_27.Thm_P2M_LevelTowerAlt_Comparison__c2at_6222f4b111ef
import Theorems.hex_01.hex_59.Thm_P2M_LevelTowerAlt_Comparison__levi_shift_5fddcd41f0c6
import Theorems.hex_fb.hex_c1.Thm_P2M_LevelTowerAlt_Comparison__term_zero_e0a132074854
import Theorems.hex_97.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_isC2At_of_isPotential
import Theorems.hex_16.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isPsh_of_isPosPot
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_67.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_congr_samePot
import Theorems.hex_51.hex_58.Thm_P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_24.hex_b7.Thm_ReciprocityTheory_AnForm_P_mixed_integral_inclusion_exclusion
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
set_option maxHeartbeats 1000000
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (hΘ : IsPotential A Θ) (hΘp : IsPosPot A Θ) (hL : IsPotential A L)
    (hs : IsSection A L s) (hsnc : IsSNC A L s m W) (hle : ∀ y, logNormSec L s y ≤ 0) (P : Fin e → LocPot X)
    (hP : ∀ i, IsPotential A (P i)) (Q : ℝ → Fin e → LocPot X) (f : ℝ → Fin e → X → ℝ) (g : ℝ → X → ℝ)
    (C : Fin e → ℝ) (C₆ : ℝ)
    (hQ : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (f t i) ∧ IsPotential A (Q t i) ∧ (∀ x, (Q t i).U x = (P i).U x) ∧
      (∀ x, ∀ y ∈ (P i).U x, (Q t i).φ x y = (P i).φ x y + f t i y) ∧ IsPsh A (Q t i + Θ.rsmul (C i)) ∧
      ∀ y ∉ bdry s, -C i * Real.log (rW L s y) ≤ f t i y ∧ f t i y ≤ C i)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (g t) ∧ ∀ y ∉ bdry s, |g t y| ≤ C₆ * Real.log (rW L s y))
    (hg0 : ∀ K ⊆ (bdry s)ᶜ, IsCompact K → TendstoUniformlyOn g (fun _ => 0) (𝓝[>] 0) K) :
    Tendsto (fun t => mInt A (Q t) (g t)) (𝓝[>] 0) (𝓝 0) := by
  classical
  choose D hD0 hD _ using fun i => TailBoundAlt.exists_psh_chern_bound A Θ (P i) hΘ hΘp (hP i)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ i, (|C i| + D i) + 1 := ⟨_, rfl⟩
  have hci : ∀ i, |C i| + D i + 1 ≤ c := fun i => by
    have := Finset.single_le_sum (f := fun i => |C i| + D i) (fun i _ => add_nonneg (abs_nonneg _) (hD0 i))
      (Finset.mem_univ i)
    linarith
  have hc0 : 0 < c := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |C i| + D i) fun i _ => add_nonneg (abs_nonneg _) (hD0 i)
    linarith
  have hΘ' : IsPotential A (Θ.rsmul c) := isPotentialRsmul A c Θ hΘ
  have hΘ'p : IsPosPot A (Θ.rsmul c) := fun x j y hy w hw => by
    have := TailChernBound.levi_smul' c (c2at A hΘ x j hy.1 hy.2) w
    exact lt_of_lt_of_eq (mul_pos hc0 (hΘp x j y hy w hw)) this.symm
  have hT : ∀ i, IsPotential A (P i + Θ.rsmul c) := fun i => isPotentialAdd A _ _ (hP i) hΘ'
  have hTp : ∀ i, IsPosPot A (P i + Θ.rsmul c) := fun i x j y hy w hw => by
    have h1 := hD i x j y ⟨hy.1, hy.2.2, hy.2.1⟩ w
    have h2 := levi_shift (c2at A (isPotentialAdd A _ _ (isPotentialRsmul A (D i) Θ hΘ) (hP i)) x j hy.1 ⟨hy.2.2, hy.2.1⟩)
      (c2at A hΘ x j hy.1 hy.2.2) (c - D i) 0 w
    have h3 : (P i + Θ.rsmul c).φ x ∘ (A.chart j).symm = fun z => ((Θ.rsmul (D i) + P i).φ x ∘ (A.chart j).symm) z +
        (c - D i) * (Θ.φ x ∘ (A.chart j).symm) z + 0 := by
      funext z
      show (P i).φ x _ + c * Θ.φ x _ = D i * Θ.φ x _ + (P i).φ x _ + (c - D i) * Θ.φ x _ + 0
      ring
    rw [h3, h2]
    have := mul_pos (show 0 < c - D i by linarith [hci i, abs_nonneg (C i)]) (hΘp x j y ⟨hy.1, hy.2.2⟩ w hw)
    linarith
  have hlog : ∀ y, 1 ≤ Real.log (rW L s y) := fun y => by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le (rW_ge L s hle y))]
    exact rW_ge L s hle y
  have hQ' := eventually_all.2 hQ
  have hsm : ∀ {v : X → ℝ}, A.Smooth v → A.Smooth fun y => v y - c := fun hv j => (hv j).sub contDiffOn_const
  have hterm : ∀ S : Finset (Fin e), Tendsto (fun t => mInt A (fun i => (if i ∈ S then P i + Θ.rsmul c else Θ.rsmul c) +
      LocPot.ofFun (if i ∈ S then fun y => f t i y - c else fun _ => 0)) (g t)) (𝓝[>] 0) (𝓝 0) := by
    intro S
    refine term_zero A (fun i => if i ∈ S then P i + Θ.rsmul c else Θ.rsmul c) L s m W
      (fun i => by split_ifs; exacts [hT i, hΘ']) (fun i => by split_ifs; exacts [hTp i, hΘ'p]) hL hs hsnc hle (2 * c) C₆
      (by linarith) (fun t i => if i ∈ S then fun y => f t i y - c else fun _ => 0) g ?_ hg hg0
    filter_upwards [hQ'] with t ht
    refine ⟨fun i => ?_, fun i => ?_, fun i y hy => ?_⟩
    · split_ifs
      exacts [hsm (ht i).1, fun j => contDiffOn_const]
    · split_ifs
      · obtain ⟨-, h2, h3, h4, h5, -⟩ := ht i
        intro x j y hy w
        have hyP : (A.chart j).symm y ∈ (P i).U x := hy.2.1.1
        have hyT : (A.chart j).symm y ∈ Θ.U x := hy.2.1.2
        have hyQ : (A.chart j).symm y ∈ (Q t i + Θ.rsmul (C i)).U x := ⟨(h3 x).symm ▸ hyP, hyT⟩
        have a1 := h5 x j y ⟨hy.1, hyQ⟩ w
        have a2 := levi_shift (c2at A (isPotentialAdd A _ _ h2 (isPotentialRsmul A (C i) Θ hΘ)) x j hy.1 hyQ)
          (c2at A hΘ x j hy.1 hyT) (c - C i) (-c) w
        have a3 : (P i + Θ.rsmul c + LocPot.ofFun fun y => f t i y - c).φ x ∘ (A.chart j).symm =ᶠ[𝓝 y]
            fun z => ((Q t i + Θ.rsmul (C i)).φ x ∘ (A.chart j).symm) z +
              (c - C i) * (Θ.φ x ∘ (A.chart j).symm) z + -c := by
          filter_upwards [((A.chart j).isOpen_inter_preimage_symm ((P i).isOpen_U x)).mem_nhds ⟨hy.1, hyP⟩] with z hz
          show (P i).φ x _ + c * Θ.φ x _ + (f t i _ - c) = (Q t i).φ x _ + C i * Θ.φ x _ + (c - C i) * Θ.φ x _ + -c
          rw [h4 x _ hz.2]
          ring
        rw [levi_congr a3, a2]
        have := mul_nonneg (show 0 ≤ c - C i by linarith [hci i, le_abs_self (C i), hD0 i])
          (TailBoundAlt.isPsh_of_isPosPot A Θ hΘp x j y ⟨hy.1, hyT⟩ w)
        linarith
      · refine TailBoundAlt.isPsh_congr A _ _ (TailBoundAlt.isPsh_of_isPosPot A _ hΘ'p) (fun x y hy => hy.1) ?_
        funext x y
        exact add_zero _
    · have h1 := hlog y
      split_ifs
      · obtain ⟨h2, h3⟩ := (ht i).2.2.2.2.2 y hy
        have h4 := hci i
        have h5 := le_abs_self (C i)
        have h6 := hD0 i
        constructor
        · nlinarith
        · linarith
      · exact ⟨by nlinarith, le_rfl⟩
  have hsum := tendsto_finsetSum Finset.univ fun S (_ : S ∈ Finset.univ) => (hterm S).const_mul ((-1 : ℝ) ^ (e - S.card))
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hQ', hg] with t ht hgt
  have hΦ : ∀ i, IsPotential A (P i + Θ.rsmul c + LocPot.ofFun fun y => f t i y - c) := fun i =>
    isPotentialAdd A _ _ (hT i) (isPotential_ofFun A _ (hsm (ht i).1))
  have h1 := mixed_integral_inclusion_exclusion A (Θ.rsmul c) _ hΘ' hΦ (g t) hgt.1
  have h2 := (mInt_congr_samePot e X A Set.univ (Q t)
    (fun i => P i + Θ.rsmul c + (LocPot.ofFun fun y => f t i y - c) + (Θ.rsmul c).rsmul (-1)) (g t) (g t)
    (by simp [IsNull]) (fun i x _ => ⟨(P i).U x, (P i).isOpen_U x, (P i).mem_U x, fun _ => c,
      fun j => analyticOnNhd_const, fun y hy => by
        show (Q t i).φ x y - ((P i).φ x y + c * Θ.φ x y + (f t i y - c) + -1 * (c * Θ.φ x y)) = c
        rw [(ht i).2.2.2.1 x y hy]
        ring⟩)
    (fun i x _ => GlobalTheory.CompanionTheory.Ar.Cmp.OneModel.isC2At_of_isPotential A
      (isPotentialAdd A _ _ (hΦ i) (isPotentialRsmul A (-1) _ hΘ')) x) (fun _ _ => rfl)).1
  rw [h2, h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  unfold mInt integralWith locDens
  have : ∀ i, ((if i ∈ S then P i + Θ.rsmul c else Θ.rsmul c) +
      LocPot.ofFun (if i ∈ S then fun y => f t i y - c else fun _ => 0)).φ =
      (if i ∈ S then P i + Θ.rsmul c + LocPot.ofFun fun y => f t i y - c else Θ.rsmul c).φ := fun i => by
    split_ifs
    · rfl
    · funext x y
      exact add_zero _
  simp only [this]
end LevelTowerAlt.Comparison₂
