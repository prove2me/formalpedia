-- Prove2me | solution 1 for NRR.NiceMV.zeroFiber_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:35.114304+00:00
-- url     : https://prove2.me/submissions/1f252672-e672-4a48-9ca3-1b6bcc6efb9f

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_5d.hex_0d.Thm_NRR_NiceMV_exists_zero

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    (φ.zeroFiber x).Nonempty := by
  obtain ⟨y, hy⟩ := φ.exists_zero x
  exact ⟨y, hy⟩
end NRR.NiceMV
