-- Prove2me | solution 2 for Airr_994VCY.OV100.vec3_lagrange_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:26:32.714186+00:00
-- url     : https://prove2.me/submissions/b69c83d3-10bc-4bcc-8ce0-7877d64ed302

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (b s : Vec3) :
    Vec3.crossNorm2 b s + (Vec3.dot b s) * (Vec3.dot b s) = Vec3.norm2 b * Vec3.norm2 s := by
  dsimp [Vec3.crossNorm2, Vec3.dot, Vec3.norm2]
  rcases b with ⟨bx, by_, bz⟩; rcases s with ⟨sx, sy, sz⟩
  dsimp only
  -- Order variables: bx < by_ < bz < sx < sy < sz
  have sw1 : ∀ t, by_ * (bx * t) = bx * (by_ * t) := fun t => Int.mul_left_comm _ _ t
  have sw2 : ∀ t, bz * (bx * t) = bx * (bz * t) := fun t => Int.mul_left_comm _ _ t
  have sw3 : ∀ t, bz * (by_ * t) = by_ * (bz * t) := fun t => Int.mul_left_comm _ _ t
  have sw4 : ∀ t, sx * (bx * t) = bx * (sx * t) := fun t => Int.mul_left_comm _ _ t
  have sw5 : ∀ t, sx * (by_ * t) = by_ * (sx * t) := fun t => Int.mul_left_comm _ _ t
  have sw6 : ∀ t, sx * (bz * t) = bz * (sx * t) := fun t => Int.mul_left_comm _ _ t
  have sw7 : ∀ t, sy * (bx * t) = bx * (sy * t) := fun t => Int.mul_left_comm _ _ t
  have sw8 : ∀ t, sy * (by_ * t) = by_ * (sy * t) := fun t => Int.mul_left_comm _ _ t
  have sw9 : ∀ t, sy * (bz * t) = bz * (sy * t) := fun t => Int.mul_left_comm _ _ t
  have sw11 : ∀ t, sz * (bx * t) = bx * (sz * t) := fun t => Int.mul_left_comm _ _ t
  have sw12 : ∀ t, sz * (by_ * t) = by_ * (sz * t) := fun t => Int.mul_left_comm _ _ t
  have sw13 : ∀ t, sz * (bz * t) = bz * (sz * t) := fun t => Int.mul_left_comm _ _ t
  have p1 : sy * sx = sx * sy := Int.mul_comm _ _
  have p2 : sz * sx = sx * sz := Int.mul_comm _ _
  have p3 : sz * sy = sy * sz := Int.mul_comm _ _
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
    sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw11, sw12, sw13, p1, p2, p3]
  omega
