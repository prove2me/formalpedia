-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecOnR.isLocalizedModule_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:01.698537+00:00
-- url     : https://prove2.me/submissions/31d059d2-2175-4797-b27d-365a7064d3cb

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_39.hex_8d.Thm_GlobalTheory_AbLaw_SecOn_isLocalizedModule_of_ringHom
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_QCoh_isLocalizedModule_of_ringHom
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
open GlobalTheory.AbLaw.SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.SecOnR
theorem _root_.solution (hM : M.IsLB) (hV : IsCompact (V : Set X))
    (hV' : IsQuasiSeparated (V : Set X)) (r : R) (h : W ≤ V) (hW : W = X.basicOpen (cst f V r)) :
    IsLocalizedModule.Away r (restrict f M h) :=
  letI : Module R (SecOn M V) := inferInstanceAs (Module R (SecOnR f M V))
  letI : Module R (SecOn M W) := inferInstanceAs (Module R (SecOnR f M W))
  SecOn.isLocalizedModule_of_ringHom hM hV hV' (cst f V) r h hW (fun _ _ => rfl)
    (fun a s => congrArg (· • s) (rs_cst f h a).symm) (restrict f M h) fun _ => rfl
end GlobalTheory.AbLaw.SecOnR
