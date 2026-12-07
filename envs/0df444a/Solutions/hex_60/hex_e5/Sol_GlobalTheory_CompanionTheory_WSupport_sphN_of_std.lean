-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WSupport.sphN_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:55.363325+00:00
-- url     : https://prove2.me/submissions/459aa7f2-cc3b-4d24-88ff-f438c8d296dd

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_12.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSphericalNumberField
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSphericalVectorTheta
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_45.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
import Definitions.hex_79.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportProperty
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSupport
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.WSupport
theorem _root_.solution (hS : Ad3.K.QuadraticBaseChangeGL3.Th.STDSPH K) (h2 : Module.finrank ℚ K = 2) {c : HeckeCharacter K} {v : Pl}
    (m : LM c v) (hok : m.ok) (hU : Unr c v) (hstd : m.std) : SphN m.W := by
  cases m with
  | sp w₁ w₂ Φ =>
    obtain ⟨hne, -, -⟩ := hok
    have hΦ : Φ = _ := hstd
    subst hΦ
    exact (hS h2 c v hU _ (Or.inl ⟨w₁, w₂, inferInstance, inferInstance, hne, rfl⟩)).1
  | ns w σ η Φ =>
    obtain ⟨hu, hσ, hη, -⟩ := hok
    have hΦ : Φ = _ := hstd
    subst hΦ
    exact (hS h2 c v hU _ (Or.inr ⟨w, inferInstance, hu, σ, η, hσ, hη, rfl⟩)).1
end GlobalTheory.CompanionTheory.WSupport
