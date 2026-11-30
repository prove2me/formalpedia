-- Prove2me | solution 1 for N4Code.class1_W5_subset_W3prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:32.51371+00:00
-- url     : https://prove2.me/submissions/5ac1a5b2-0b0d-4148-994b-bd22526c7e54

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_59.hex_76.Thm_N4Code_class1_W3prime_w6_window
import Theorems.hex_6e.hex_81.Thm_N4Code_class1_W3prime_w3_box
import Theorems.hex_f6.hex_f3.Thm_N4Code_class1_W3prime_w6_box

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hle : count C 3 ≤ count C 6) (hW5 : W5mem C d w3 w6) :
    W3primeMem C d w3 w6 := by
  rcases hW5 with ⟨hsum, hdiff, hth, hw3le, hw6le⟩
  have hwin := class1_W3prime_w6_window C w3 w6 hsum hdiff hw3le
  have hw3box := class1_W3prime_w3_box C w3 hle hw3le
  have hw6box := class1_W3prime_w6_box C w6 hwin.1 hwin.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact hdiff
  · exact hth
  · exact hw3box.1
  · exact hw3box.2
  · exact hw6box.1
  · exact hw6box.2
end N4Code
