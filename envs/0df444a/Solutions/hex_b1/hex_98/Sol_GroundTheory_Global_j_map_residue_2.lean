-- Prove2me | solution 2 for GroundTheory.Global.j_map_residue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:20.695373+00:00
-- url     : https://prove2.me/submissions/21af9c97-abe2-495c-babf-dad9515e9bd4

import Mathlib
import Definitions.hex_cd.hex_05.Def_GroundTheory_GlobalFields_ComplexMultiplication_PrimeLocalization
import Definitions.hex_38.hex_45.Def_GroundTheory_GlobalFields_ComplexMultiplication_GoodReductionAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
variable {L : Type*} [Field L] [NumberField L]
theorem solution {R : Type*} [CommRing R] [IsLocalRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] : (W.map (residue R)).j = residue R W.j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
