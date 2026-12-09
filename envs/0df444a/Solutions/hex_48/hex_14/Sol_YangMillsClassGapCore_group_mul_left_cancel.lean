-- Prove2me | solution 1 for YangMillsClassGapCore.group_mul_left_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:30:44.970214+00:00
-- url     : https://prove2.me/submissions/a46cd128-a2d1-4901-92e0-9e78af95db2a

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution {G : Type} (grp : GroupOps G)
    {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by
  have h1 : grp.mul (grp.inv a) (grp.mul a b) = grp.mul (grp.inv a) (grp.mul a c) :=
    congrArg (grp.mul (grp.inv a)) h
  rw [← grp.mul_assoc, ← grp.mul_assoc, grp.mul_left_inv, grp.one_mul, grp.one_mul] at h1
  exact h1
