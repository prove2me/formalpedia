-- Prove2me | solution 1 for Gleason.parallelValues_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:48:05.280961+00:00
-- url     : https://prove2.me/submissions/0b710593-dfce-4b1b-bf5f-a484717ec3af

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_3b.hex_e1.Thm_Gleason_mem_equator_of_latitude_eq_zero
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hE : ∀ e ∈ equator p, f e = 0) :
    parallelValues p f 0 = {0} := by
  obtain ⟨e₁, he₁, hpe₁⟩ := exists_unit_orthogonal p
  ext x
  constructor
  · rintro ⟨s, ⟨hs, hl⟩, rfl⟩
    exact hE s (mem_equator_of_latitude_eq_zero hs hl)
  · rintro rfl
    exact ⟨e₁, ⟨⟨he₁, hpe₁.ge⟩, by rw [latitude, hpe₁]; norm_num⟩, hE e₁ ⟨he₁, hpe₁⟩⟩
end Gleason
