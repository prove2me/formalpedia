-- Prove2me | solution 1 for RealIntervals.BoundedInterval_contains_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:35:49.359619+00:00
-- url     : https://prove2.me/submissions/d2656eb6-fde8-4412-8c90-1e9c538bd939

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : Ioo I.left_endpoint I.right_endpoint ⊆ BoundedInterval_as_set I := by
  have ⟨a, b, lt, kind⟩ := I
  match kind with
  | IooKind => exact Eq.subset rfl
  | IocKind => exact Ioo_subset_Ioc_self
  | IcoKind => exact Ioo_subset_Ico_self
  | IccKind => exact Ioo_subset_Icc_self
end RealIntervals
