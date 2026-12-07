-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlueSign.infiniteComponent_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:21.038419+00:00
-- url     : https://prove2.me/submissions/39b5f4c2-644a-4968-b6e6-9b431dea9c6b

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Theorems.hex_63.hex_24.Thm_GlobalTheory_CompanionTheory_GlueSign_heckeChar_apply
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlueSign
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GlobalTheory.CompanionTheory.GlueSign
theorem _root_.solution (w : InfinitePlace ℚ) (a : (w.Completion)ˣ) :
    (((Quadratic.heckeChar K).infiniteComponent w a : Circle) : ℂ) = Quadratic.galChar K (infiniteLocalSymbol K w a) := by
  change (((Quadratic.heckeChar K) (IdeleClassGroup.mk ℚ (IdeleGroup.infiniteEmbedding w a)) : Circle) : ℂ) = _
  rw [heckeChar_apply, reciprocityMap_mk, ideleSymbol_infiniteEmbedding]
end GlobalTheory.CompanionTheory.GlueSign
