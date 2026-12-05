-- Prove2me | solution 1 for GlobalTheory.StepGlobalPf.mapM_twistM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:17:41.294667+00:00
-- url     : https://prove2.me/submissions/933135bf-2adc-4963-bada-361166a2d0eb

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
import Definitions.hex_85.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthsModuloSubmoduleAgreeStatement
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCongruenceValEqHeckeValueIdealOffSupportValStatement
import Definitions.hex_29.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalOfArtinReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open GlobalTheory GlobalTheory.StepGlobalPf
variable {D : D7} (i : D.nd.Loc)
theorem solution {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (χ : GE D.nd →* (D.nd.O i)ˣ)
    (g : GE D.nd) :
    mapM (toK D.nd i) (twistM M χ) g = toK D.nd i ((χ g : (D.nd.O i)ˣ) : D.nd.O i) • mapM (toK D.nd i) M g := by
  ext a b
  simp [mapM, twistM, RingHom.mapMatrix_apply, Matrix.map_apply]
