-- Prove2me | solution 1 for GlobalTheory.T.pointParameterIsTypeParameter_of_tame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:33:54.743285+00:00
-- url     : https://prove2.me/submissions/585da724-09fd-43f3-b4ae-d38c6bf0be0e

import Mathlib
import Definitions.hex_25.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParameterIsTypeParameterOfTame
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_75.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParameterIsTypeParameterOfTameStatement
import Theorems.hex_0e.hex_94.Thm_GlobalTheory_ParOfPoint_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, (∀ S : Formalism.L2.ParC D, ∃ σ' : D.ntypes.Par, ∀ w, D.ntypes.locPar σ' w = isoLoc D.nd D.naut S.1 w) → SumRepresentations.tie0 D → SumRepresentations.adm5 D → (∀ (k : Fin 2) (v : D.nd.PlG k), IsSplitPl D.host (D.naut.plGw k v)) → LabDepth D → DepthZ D → ParSurj D := by
  first | exact @GlobalTheory.ParOfPoint.main | exact GlobalTheory.ParOfPoint.main | (intros; apply GlobalTheory.ParOfPoint.main <;> assumption)
