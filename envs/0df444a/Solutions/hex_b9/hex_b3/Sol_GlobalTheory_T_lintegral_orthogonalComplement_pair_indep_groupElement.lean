-- Prove2me | solution 1 for GlobalTheory.T.lintegral_orthogonalComplement_pair_indep_groupElement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:11:17.008695+00:00
-- url     : https://prove2.me/submissions/fcb865aa-ae58-4932-8512-d0cd3879e3ea

import Mathlib
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupEleme
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Theorems.hex_79.hex_f5.Thm_GlobalTheory_TwoStepIndep_lintegral_pairOf_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] (M : ℕ) (J : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (x : Fin 1 → Fin (M + 1) → E) (a : F) (B : Matrix (Fin (M + 1)) (Fin M) E) (J' : Matrix (Fin M) (Fin M) E) (m' : Measure (Fin 1 → Fin M → R ⊗[F] E)), StepData σ J x a B J' → IsInvTup R σ J' m' → ∀ (y : Fin 1 → Fin (M + 1) → R ⊗[F] E) (g k : HA R σ J), g • ratTup (F := F) R x = k • ratTup (F := F) R x → ∀ f : (Fin 2 → Fin (M + 1) → R ⊗[F] E) → ℝ≥0∞, Measurable f → ∫⁻ y', f (pairOf R σ J B y g y') ∂m' = ∫⁻ y', f (pairOf R σ J B y k y') ∂m' := by
  first | exact @GlobalTheory.TwoStepIndep.lintegral_pairOf_eq | exact GlobalTheory.TwoStepIndep.lintegral_pairOf_eq | (intros; apply GlobalTheory.TwoStepIndep.lintegral_pairOf_eq <;> assumption)
end _root_.GlobalTheory.T
