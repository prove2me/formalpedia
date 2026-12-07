-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdThetaExists.finrank_eq_two_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:24.312036+00:00
-- url     : https://prove2.me/submissions/bbdc6061-8ec9-4f3e-923a-ed5dbc301246

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdThetaExists
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.StdThetaExists
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (v : Pl) (w : PlK K)
    [i : w.asIdeal.LiesOver v.asIdeal] (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) :
    Module.finrank (Qv v) (Kv K w) = 2 := by
  haveI : Unique (SemiLocal.PlacesOver K v) := ⟨⟨⟨w, i⟩⟩, fun x => Subtype.ext (hu x.1 x.2)⟩
  have hs := (SemiLocal.sum_finrank_eq K v).trans h2
  rw [Fintype.sum_unique] at hs
  have : (default : SemiLocal.PlacesOver K v) = ⟨w, i⟩ := Subsingleton.elim _ _
  rw [this] at hs
  exact hs
end GlobalTheory.CompanionTheory.StdThetaExists
