-- Prove2me | solution 1 for GlobalTheory.PlaceSum.mem_finite_residueChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:49:31.261205+00:00
-- url     : https://prove2.me/submissions/0b3a17d5-3cc2-4186-87b2-d5ac6d1b968a

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Theorems.hex_0a.hex_b9.Thm_GlobalTheory_PlaceSum_residueCharacteristic_eq_iff
import Theorems.hex_39.hex_d8.Thm_GlobalTheory_PlaceSum_adicAbv_natCast_ne_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.PlaceSum
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.PlaceSum
theorem _root_.solution {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ (finite_mulSupport_adicAbv_natCast (F := F) hp).toFinset ↔ resP v = p := by
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, adicAbv_natCast_ne_one_iff, residueCharacteristic_eq_iff v hp]
end GlobalTheory.PlaceSum
