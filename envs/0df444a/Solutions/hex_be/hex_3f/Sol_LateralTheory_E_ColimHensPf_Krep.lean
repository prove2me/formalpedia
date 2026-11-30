-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.Krep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:39.45215+00:00
-- url     : https://prove2.me/submissions/05741bfe-8ec9-4212-af6f-8bc12e39eb1e

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_12.hex_70.Thm_LateralTheory_E_ColimHensPf_iota_nat
import Theorems.hex_c9.hex_9a.Thm_LateralTheory_E_ColimHensPf_mapI
import Theorems.hex_d8.hex_63.Thm_LateralTheory_E_ColimHensPf_phi_eq
import Theorems.hex_1f.hex_1c.Thm_LateralTheory_E_ColimHensPf_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
variable (hc : IsColimit c)
include hc
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution (I : Ideal B) {k : c.pt} (hk : k ∈ I.map (phi β c)) :
    ∃ j, ∃ x : D.obj j, x ∈ I.map (β.app j).hom ∧ (c.ι.app j).hom x = k := by
  have hk' : k ∈ Ideal.span (phi β c '' I) := hk
  clear hk
  induction hk' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨(IsFiltered.nonempty (C := J)).some, _, Ideal.mem_map_of_mem _ hi, phi_eq β c _ i⟩
  | zero => exact ⟨(IsFiltered.nonempty (C := J)).some, 0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨j1, x1, h1, rfl⟩ := hx
    obtain ⟨j2, x2, h2, rfl⟩ := hy
    refine ⟨IsFiltered.max j1 j2, (D.map (IsFiltered.leftToMax j1 j2)).hom x1 +
      (D.map (IsFiltered.rightToMax j1 j2)).hom x2, add_mem (mapI β I _ h1) (mapI β I _ h2), ?_⟩
    rw [map_add, iota_nat, iota_nat]
  | smul a x _ hx =>
    obtain ⟨j2, x2, h2, rfl⟩ := hx
    obtain ⟨j1, y, rfl⟩ := rep hc a
    refine ⟨IsFiltered.max j1 j2, (D.map (IsFiltered.leftToMax j1 j2)).hom y *
      (D.map (IsFiltered.rightToMax j1 j2)).hom x2, Ideal.mul_mem_left _ _ (mapI β I _ h2), ?_⟩
    rw [map_mul, iota_nat, iota_nat, smul_eq_mul]
end LateralTheory.E.ColimHensPf
