-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.mem_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:15.446134+00:00
-- url     : https://prove2.me/submissions/fb69811b-6cfb-4659-bd4f-69b0fd8fc299

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_1c.hex_b3.Thm_Formalism_MainNotions_OrbitPlaces_bs_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {X : Inst D L} {p : ℕ} {t : HH D} : t ∈ reps X p ↔ X.bs (stepP D p) t = t := by
  unfold reps
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, _, rfl⟩; exact bs_idem X _ s
  · intro h; exact ⟨t, Finset.mem_univ _, h⟩
end Formalism.MainNotions.OrbitPlaces
