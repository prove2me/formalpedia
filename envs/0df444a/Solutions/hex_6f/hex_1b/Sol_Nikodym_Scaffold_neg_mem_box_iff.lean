-- Prove2me | solution 1 for Nikodym.Scaffold.neg_mem_box_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:45.471492+00:00
-- url     : https://prove2.me/submissions/65a9180f-c042-47e5-835a-58574bd39ffa

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_e6.hex_43.Thm_Nikodym_Scaffold_box_neg
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.emb_apply

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} : -x ∈ box σ T ↔ x ∈ box σ T :=
  ⟨fun hx ↦ by simpa using box_neg hx, box_neg⟩
end Nikodym.Scaffold
