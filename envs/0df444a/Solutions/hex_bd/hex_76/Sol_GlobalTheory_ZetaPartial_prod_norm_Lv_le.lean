-- Prove2me | solution 1 for GlobalTheory.ZetaPartial.prod_norm_Lv_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:48.439866+00:00
-- url     : https://prove2.me/submissions/d5b3a657-4c29-4287-8132-f111988fd4b0

import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
import Definitions.hex_44.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrder
import Definitions.hex_a8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrderStatement
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_13.hex_57.Thm_GlobalTheory_ZetaPartial_invSq_le_half
import Theorems.hex_d9.hex_82.Thm_GlobalTheory_ZetaPartial_invSq_nonneg
import Theorems.hex_29.hex_10.Thm_GlobalTheory_ZetaPartial_summable_invSq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
private theorem portHelper64a1e6e9c806 (w : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm w.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm w
end Product
end GlobalTheory.LFun
end
end


section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
private theorem portHelpere31330187533 (w : HeightOneSpectrum (𝓞 E)) {s : ℕ} (hs : 2 ≤ s) :
    ‖locL (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) w (s : ℂ)‖ ≤ Real.exp (2 * invSq w) := by
  have hN : (1 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by exact_mod_cast GlobalTheory.LFun.portHelper64a1e6e9c806 w
  have e : locL (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) w (s : ℂ) = (1 - npow w (-(s : ℂ)))⁻¹ := by
    simp [locL]
  set z := npow w (-(s : ℂ)) with hzdef
  have hz : ‖z‖ ≤ invSq w := by
    rw [hzdef, norm_npow]
    simp only [Complex.neg_re, Complex.natCast_re]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by have : (2 : ℝ) ≤ s := (by exact_mod_cast hs); linarith)
  have hh := invSq_le_half w
  have h1 : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have hpos : 0 < 1 - ‖z‖ := by linarith
  rw [e, norm_inv]
  calc ‖1 - z‖⁻¹ ≤ (1 - ‖z‖)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 + 2 * ‖z‖ := by
        have hm := inv_mul_cancel₀ hpos.ne'
        have hi := inv_pos.2 hpos
        nlinarith [norm_nonneg z]
    _ ≤ 1 + 2 * invSq w := by linarith
    _ ≤ Real.exp (2 * invSq w) := by linarith [Real.add_one_le_exp (2 * invSq w)]
end GlobalTheory.ZetaPartial
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]

theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s : ℕ),
    2 ≤ s → ∃ C : ℝ, ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∏ v ∈ S, ‖Lv (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) v (s : ℂ)‖ ≤ C := by
  intro F E _ _ _ _ _ s hs
  classical
  refine ⟨Real.exp (2 * ∑' w, invSq (E := E) w), fun S => ?_⟩
  have hdisj : (S : Set (HeightOneSpectrum (𝓞 F))).PairwiseDisjoint (fun v => aboveF (L := E) F v) :=
    fun v _ v' _ hne => Finset.disjoint_left.2 fun w h1 h2 =>
      hne ((mem_aboveF.1 h1).symm.trans (mem_aboveF.1 h2))
  calc ∏ v ∈ S, ‖Lv (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) v (s : ℂ)‖
        ≤ ∏ v ∈ S, ∏ w ∈ aboveF (L := E) F v, Real.exp (2 * invSq w) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v _ => ?_
          unfold Lv
          exact (Finset.norm_prod_le _ _).trans
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun w _ => GlobalTheory.ZetaPartial.portHelpere31330187533 w hs)
    _ = ∏ w ∈ S.biUnion (fun v => aboveF (L := E) F v), Real.exp (2 * invSq w) :=
          (Finset.prod_biUnion hdisj).symm
    _ = Real.exp (2 * ∑ w ∈ S.biUnion (fun v => aboveF (L := E) F v), invSq w) := by
          rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * ∑' w, invSq (E := E) w) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact summable_invSq.sum_le_tsum _ (fun w _ => invSq_nonneg w)
