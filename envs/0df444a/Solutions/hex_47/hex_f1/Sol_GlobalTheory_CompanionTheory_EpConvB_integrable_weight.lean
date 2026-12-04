-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.integrable_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:20:09.20365+00:00
-- url     : https://prove2.me/submissions/51fe93b0-581d-4bf4-bfa5-c2d319669a8f

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_ef.hex_26.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_nonneg
import Theorems.hex_cf.hex_7b.Thm_GlobalTheory_CompanionTheory_EpConvB_continuous_adeleWeight
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ed.hex_9e.Thm_GroundTheory_Global_continuous_ideleModule_val
import Theorems.hex_5a.hex_4c.Thm_GroundTheory_Global_finiteZetaBound_nonneg
import Theorems.hex_9a.hex_0d.Thm_GroundTheory_Global_ideleModule_rpow_eq
import Theorems.hex_da.hex_82.Thm_GroundTheory_Global_infiniteZetaBound_nonneg
import Theorems.hex_da.hex_82.Thm_GroundTheory_Global_integrable_zetaBound
import Theorems.hex_67.hex_97.Thm_GroundTheory_Global_norm_le_norm_homeomorphMixedSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) : ∃ A₀ : ℕ, ∀ (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (A : ℕ), A₀ ≤ A →
    Integrable (fun t : IdeleGroup K ↦ adeleWeight L A (t : 𝔸[K]) * (ideleModule K t : ℝ) ^ σ)
      (ideleMeasure K) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * σ + 2 < k := exists_nat_gt _
  refine ⟨Fintype.card (InfinitePlace K) * k, fun L A hA ↦ ?_⟩
  refine (integrable_zetaBound hσ hk L).mono'
    (((continuous_adeleWeight L A).comp Units.continuous_val).mul
      (continuous_ideleModule_val.rpow_const fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hpow : 0 ≤ (ideleModule K x : ℝ) ^ σ := Real.rpow_nonneg (ideleModule K x).2.le σ
  rw [Real.norm_of_nonneg (mul_nonneg (adeleWeight_nonneg _ _ _) hpow)]
  set a := toInfinite K x
  set b := toFinite K x
  have hI := infiniteZetaBound_nonneg σ k a
  by_cases hb : (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L
  · have hfz : finiteZetaBound L σ b = finiteModule (ofFinite b) ^ σ := by
      rw [finiteZetaBound, if_pos hb]
    have hb' : (x : 𝔸[K]).2 ∈ idealFiniteAdeles L := hb
    have hw : adeleWeight L A (x : 𝔸[K]) = ((1 + ‖homeomorphMixedSpace K (x : 𝔸[K]).1‖) ^ A)⁻¹ := by
      unfold adeleWeight
      rw [if_pos hb']
    rw [hfz, ideleModule_rpow_eq, hw]
    set y := homeomorphMixedSpace K (x : 𝔸[K]).1
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
    have hF : 0 ≤ finiteModule (ofFinite b) ^ σ := by
      have := finiteModule_pos (ofFinite b)
      positivity
    have hP : 0 ≤ ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ) :=
      Finset.prod_nonneg fun w _ ↦ by positivity
    have hq : ∏ w, (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k ≤ (1 + ‖y‖) ^ A := by
      calc ∏ w, (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k
          ≤ ∏ _w : InfinitePlace K, (1 + ‖y‖) ^ k :=
            Finset.prod_le_prod (fun w _ ↦ by positivity) fun w _ ↦
              pow_le_pow_left₀ (by positivity)
                (by
                  have h : ‖(a : InfiniteAdeleRing K) w‖ ≤ ‖y‖ :=
                    norm_le_norm_homeomorphMixedSpace (x : 𝔸[K]).1 w
                  linarith) k
        _ = (1 + ‖y‖) ^ (Fintype.card (InfinitePlace K) * k) := by
            rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
        _ ≤ (1 + ‖y‖) ^ A := pow_le_pow_right₀ (by linarith) hA
    have hq0 : 0 < ∏ w, (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k :=
      Finset.prod_pos fun w _ ↦ by positivity
    have hinf : infiniteZetaBound σ k a = (∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) /
        ∏ w, (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k := by
      rw [infiniteZetaBound, Finset.prod_div_distrib]
    rw [hinf]
    calc ((1 + ‖y‖) ^ A)⁻¹ * ((∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) *
          finiteModule (ofFinite b) ^ σ)
        ≤ (∏ w, (1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k)⁻¹ *
          ((∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) *
            finiteModule (ofFinite b) ^ σ) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hq0 hq) (mul_nonneg hP hF)
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have hb' : (x : 𝔸[K]).2 ∉ idealFiniteAdeles L := hb
    have hw : adeleWeight L A (x : 𝔸[K]) = 0 := by
      unfold adeleWeight
      rw [if_neg hb']
    rw [hw, zero_mul]
    exact mul_nonneg hI (finiteZetaBound_nonneg _ _ _)
end GlobalTheory.CompanionTheory.EpConvB
