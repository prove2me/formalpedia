-- Prove2me | solution 1 for Gleason.norm_coldest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:48:38.4535+00:00
-- url     : https://prove2.me/submissions/3e87d990-a851-4c86-8b33-d6170fe1fe5f

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_0c.hex_61.Thm_Gleason_sub_inner_smul_ne_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hs : s ∈ northern p) (hsp : s ≠ p) :
    ‖coldest p s‖ = 1 := by
  have h := norm_pos_iff.mpr (sub_inner_smul_ne_zero hp hs hsp)
  rw [coldest, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
end Gleason
