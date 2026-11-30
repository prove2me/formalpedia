-- Prove2me | solution 1 for Gleason.parallelValues_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:47:20.746345+00:00
-- url     : https://prove2.me/submissions/1712b1e1-6fc4-4b2a-a7d0-b3b4804624ba

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_c8.hex_b9.Thm_Gleason_latitude_self
public import Theorems.hex_35.hex_8b.Thm_Gleason_pole_mem_northern
public import Theorems.hex_4b.hex_bf.Thm_Gleason_eq_pole_of_latitude_eq_one

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) : parallelValues p f 1 = {f p} := by
  ext x
  constructor
  · rintro ⟨s, ⟨hs, hl⟩, rfl⟩
    rw [eq_pole_of_latitude_eq_one hp hs hl]
    rfl
  · rintro rfl
    exact ⟨p, ⟨pole_mem_northern hp, latitude_self hp⟩, rfl⟩
end Gleason
