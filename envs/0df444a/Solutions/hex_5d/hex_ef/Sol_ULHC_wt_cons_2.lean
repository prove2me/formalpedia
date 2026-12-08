-- Prove2me | solution 2 for ULHC.wt_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:38.171598+00:00
-- url     : https://prove2.me/submissions/189d66d9-bde1-43c6-bf56-94228a15ece1

import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
set_option autoImplicit true
open ULHC
open Finset
theorem solution (τ w : StripSpec) (L : List StripSpec) : wt τ (w :: L) = τ.n + wt w L := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
