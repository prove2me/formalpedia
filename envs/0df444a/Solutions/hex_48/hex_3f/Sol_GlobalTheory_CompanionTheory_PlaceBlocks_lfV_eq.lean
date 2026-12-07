-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaceBlocks.lfV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:54.466483+00:00
-- url     : https://prove2.me/submissions/5fa7ec32-1de2-4c10-b59d-d4742eee0a5c

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_finprod_fib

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.PlaceBlocks
theorem _root_.solution (DK : DatK K) (c : HeckeCharacter K) (v : Pl) (s : ℂ) :
    lfV DK c v s = ∏ w ∈ fib K v, lf3 (DK.ν w) (localChar c w) s :=
  finprod_fib (fun w : PlK K => lf3 (DK.ν w) (localChar c w) s) v
end GlobalTheory.CompanionTheory.PlaceBlocks
