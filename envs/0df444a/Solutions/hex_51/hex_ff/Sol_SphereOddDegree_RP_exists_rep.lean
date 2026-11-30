-- Prove2me | solution 1 for SphereOddDegree.RP.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:26.933442+00:00
-- url     : https://prove2.me/submissions/3db18452-21b0-466f-a3f1-ada063e4e0a1

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace RP
theorem _root_.solution {n : ℕ} (q : RP n) : ∃ x : Sphere n, proj n x = q :=
  Quotient.inductionOn q (fun x => ⟨x, rfl⟩)
end RP
end SphereOddDegree
