-- Prove2me | solution 1 for Panoptic.duplicado_sube_pero_uno_a_uno_baja
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:05.479985+00:00
-- url     : https://prove2.me/submissions/97a5218d-0714-4516-8f16-239170346dd6

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Theorems.hex_6f.hex_6b.Thm_Panoptic_pq_lt_pq_dup
import Theorems.hex_cd.hex_92.Thm_Panoptic_pq_fp_lt

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution
    (s v : ℝ) (n fp fn : ℕ) (hs : 0 < s) (hd : 0 < den n fp fn)
    (hv : pq s n fp fn < v) :
    pq s n fp fn < pq (s + v) (n + 1) fp fn ∧ pq s n (fp + 1) fn < pq s n fp fn :=
  ⟨pq_lt_pq_dup s v n fp fn hd hv, pq_fp_lt s n fp fn hs hd⟩
end Panoptic
