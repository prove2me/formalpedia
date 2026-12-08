-- Prove2me | solution 2 for DiscreteGroups.sglob.DzRed.map_invT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:04:01.375181+00:00
-- url     : https://prove2.me/submissions/61c6c2f5-19e3-4e31-933f-c42f9945dfc3

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
theorem solution {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} (x : GL (Fin n) R) :
    GeneralLinearGroup.map f (GlobalTheory.CuspRep.invT n R x) = GlobalTheory.CuspRep.invT n S (GeneralLinearGroup.map f x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
