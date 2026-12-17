-- Prove2me | solution 1 for GlobalTheory.T.pair_theta_uniform_bound_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:05.334122+00:00
-- url     : https://prove2.me/submissions/01828ca2-286b-44e0-a166-90eb0ec5c9f3

import Mathlib
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamily
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamilyStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_25.hex_14.Thm_GlobalTheory_ThetaKernelDeriv_hasDerivAt_theta_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Y : Spc F E n) (W : Spc F E d) (M : Model σ Y W) (χY χW : Chr F E) (om : Rep σ Y W) (r s r' s' : ℕ), IsPair B M χY χW om r s r' s' → ∀ (m : ℕ) (φ : Fin m → (Fin n × Fin d → Af F) → ℂ) (f : ℝ → Fin m → SInf F (Fin n × Fin d)) (f₁ : Fin m → SInf F (Fin n × Fin d)), (∀ i, φ i ∈ SB (Fin n × Fin d → Af F)) → (∀ i, Tendsto (fun t : ℝ => t⁻¹ • (f t i - f 0 i)) (𝓝[≠] 0) (𝓝 (f₁ i))) → ∀ g h, HasDerivAt (fun t : ℝ => theta om (∑ i, pureA F (f t i) (φ i)) g h) (theta om (∑ i, pureA F (f₁ i) (φ i)) g h) 0 := by
  first | exact @GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_sum | exact GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_sum | (intros; apply GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_sum <;> assumption)
end _root_.GlobalTheory.T
