-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.twoStep_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:33:55.627161+00:00
-- url     : https://prove2.me/submissions/d89632b4-aab3-4eec-91cb-e3093c3127b9

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_32.hex_c7.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_pairOf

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
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E}
    {B : Matrix (Fin (M + 1)) (Fin M) E} {m : Measure (Fin 1 → Fin (M + 1) → (R ⊗[F] E))}
    {m' : Measure (Fin 1 → Fin M → (R ⊗[F] E))} {N : Measure (Fin 2 → Fin (M + 1) → (R ⊗[F] E))}
    [SFinite m'] [SFinite N] (h : TwoStep R σ J x B m m' N) {T : Type} [MeasurableSpace T]
    (τ : Measure T) [SFinite τ] (K : T × (Fin 2 → Fin (M + 1) → (R ⊗[F] E)) → ℝ≥0∞) (hK : Measurable K)
    (s : (Fin 1 → Fin (M + 1) → (R ⊗[F] E)) → HA R σ J) (hs : IsSec R σ J x s) :
    ∫⁻ y, ∫⁻ t, ∫⁻ y', K (t, pairOf R σ J B y (s y) y') ∂m' ∂τ ∂m = ∫⁻ t, ∫⁻ X, K (t, X) ∂N ∂τ := by
  rw [lintegral_lintegral_swap (f := fun t X => K (t, X)) hK.aemeasurable,
    h (fun X => ∫⁻ t, K (t, X) ∂τ) hK.lintegral_prod_left' s hs]
  refine lintegral_congr fun y => ?_
  exact lintegral_lintegral_swap (f := fun t y' => K (t, pairOf R σ J B y (s y) y'))
    (hK.comp (measurable_fst.prodMk
      ((continuous_pairOf σ R J B y (s y)).measurable.comp measurable_snd))).aemeasurable
end GlobalTheory.GaugeEx.GramDensity
