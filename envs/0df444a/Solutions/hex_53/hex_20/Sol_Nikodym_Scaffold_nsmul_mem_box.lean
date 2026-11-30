-- Prove2me | solution 1 for Nikodym.Scaffold.nsmul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:27:38.503006+00:00
-- url     : https://prove2.me/submissions/d49c9917-cc8c-4942-a29b-7b349e6b83b4

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_cb.hex_07.Thm_Nikodym_Scaffold_zsmul_mem_box
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) : n • x ∈ box σ (n * T) := by
  simpa using zsmul_mem_box hx n
end Nikodym.Scaffold
