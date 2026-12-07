-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankOneLoc.mass_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:26.910482+00:00
-- url     : https://prove2.me/submissions/76e5d58b-e5bc-4090-b38e-9f7f7609bb13

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_ed.hex_1d.Thm_GlobalTheory_CompanionTheory_RankOneLoc_ae_fib
import Theorems.hex_ab.hex_37.Thm_GlobalTheory_CompanionTheory_RankOneLoc_even_of_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_d3.Thm_GlobalTheory_CompanionTheory_RankOneLoc_cd_surj
import Theorems.hex_2f.hex_f6.Thm_PI_VolStabS_DensGen_ae_fib


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {J : Matrix (Fin 1) (Fin 1) E} {b2 : Module.Basis (Fin 2) F E} {δ : E} {D j₀ : F}
  {v : HeightOneSpectrum (𝓞 F)}
  {m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
  {L : Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
namespace GlobalTheory.CompanionTheory.RankOneLoc
theorem _root_.solution (h0 : b2 0 = 1) (h1 : b2 1 = δ) (hσ : σ δ = -δ) (hD : δ * δ = algebraMap F E D)
    (hj : J 0 0 = algebraMap F E j₀)
    (hfib : ∀ s, ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), gramR (Fv F v) σ J X = (hermScal (Fv F v) σ s).1)
    (h2 : Valued.v (2 : Fv F v) = 1)
    (vD : Valued.v (algebraMap F (Fv F v) D) = 1) (vj : Valued.v (algebraMap F (Fv F v) j₀) = 1)
    (hns : ¬ IsSquare (algebraMap F (Fv F v) D)) {s : Fv F v} {k : ℕ}
    (hs : Valued.v s = WithZero.exp (-(k : ℤ))) (hk : ¬ Even k) : m (hermScal (Fv F v) σ s) L = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 (ae_fib h0 h1 hσ hD hj hfib s))
  intro X _ hP
  obtain ⟨a, c, hac⟩ := cd_surj h0 h1 (X 0 0)
  exact hk (even_of_norm h2 vD vj hns hs (hP a c hac))
end GlobalTheory.CompanionTheory.RankOneLoc
