-- Prove2me | solution 1 for GlobalTheory.T.compact_support_schwartz_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:46.646235+00:00
-- url     : https://prove2.me/submissions/f12f807c-800f-4e7f-beeb-b65a77f9b1b2

import Mathlib
import Definitions.hex_e9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecay
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecayStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_73.hex_e5.Thm_GlobalTheory_TateConvBasis_integrable_norm_mul_absE_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (m : ℕ) (b₀ : Module.Basis (Fin m) F E) (g : AE F E → ℂ), Continuous g →
    (∃ K : Set (Fin m → FiniteAdeleRing (𝓞 F) F), IsCompact K ∧ ∀ a, (fun i => ((Algebra.TensorProduct.basis (AF F) b₀).equivFun a i).2) ∉ K → g a = 0) →
    (∀ N : ℕ, ∃ C : ℝ, ∀ a, ‖g a‖ * (1 + ‖fun i => evI F ((Algebra.TensorProduct.basis (AF F) b₀).equivFun a i)‖) ^ N ≤ C) →
    ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure → ∀ z : ℕ, 2 ≤ z → Integrable (fun l : (AE F E)ˣ => ‖g l.1‖ * (absE F E l : ℝ) ^ z) μ := by
  first | exact @GlobalTheory.TateConvBasis.integrable_norm_mul_absE_pow | exact GlobalTheory.TateConvBasis.integrable_norm_mul_absE_pow | (intros; apply GlobalTheory.TateConvBasis.integrable_norm_mul_absE_pow <;> assumption)
end _root_.GlobalTheory.T
