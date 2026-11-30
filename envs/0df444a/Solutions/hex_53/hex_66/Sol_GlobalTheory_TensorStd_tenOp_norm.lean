-- Prove2me | solution 1 for GlobalTheory.TensorStd.tenOp_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:11.152569+00:00
-- url     : https://prove2.me/submissions/662daafb-3b8a-41d5-b2fe-ad3a25f95042

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
import Theorems.hex_23.hex_20.Thm_GlobalTheory_TensorStd_tenOp_apply
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
namespace GlobalTheory.TensorStd
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ}
private lemma inner_map_of_norm_eq (A : V →L[ℂ] V) (hA : ∀ v, ‖A v‖ = ‖v‖) (u w : V) :
    inner ℂ (A u) (A w) = inner ℂ u w :=
  (⟨A.toLinearMap, hA⟩ : V →ₗᵢ[ℂ] V).inner_map_map u w
end GlobalTheory.TensorStd
namespace GlobalTheory
open TensorStd
end GlobalTheory
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
open GlobalTheory GlobalTheory.TensorStd
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ}
namespace GlobalTheory.TensorStd
theorem _root_.solution (C : Fin k → Fin k → ℂ) (A : V →L[ℂ] V)
    (hC : ∀ d e, ∑ c, C c e * star (C c d) = if e = d then 1 else 0) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (y : PiLp 2 (fun _ : Fin k => V)) : ‖tenOp C A y‖ = ‖y‖ := by
  have key : inner ℂ (tenOp C A y) (tenOp C A y) = inner ℂ y y := by
    simp only [PiLp.inner_apply, tenOp_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, inner_map_of_norm_eq A hA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e, ∑ c, C c d * ((starRingEnd ℂ) (C c e) * inner ℂ (y e) (y d)) =
        (if d = e then 1 else 0) * inner ℂ (y e) (y d) := by
      intro e
      rw [← hC e d, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Complex.star_def]
      ring
    simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), key]
end GlobalTheory.TensorStd
