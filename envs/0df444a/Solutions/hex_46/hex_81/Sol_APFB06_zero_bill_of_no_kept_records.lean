-- Prove2me | solution 1 for APFB06.zero_bill_of_no_kept_records
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-01T02:54:18.242686+00:00
-- url     : https://prove2.me/submissions/6e25f624-115b-40c6-b350-872983ce6db4

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill

/-! Foundation Inputs 2026-11-28.1, B06 sentence 10. Billing and the
fragment ledger refer to the same whole word in its starting context. -/
set_option autoImplicit false
open APFPaper1.Continuation
open APFB06

theorem solution
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon)
    (g : Context) (w : WordFrom Frag g) (empty : keptByFragments keptFrag g w.2 = ∅) :
    (calibration g (resource g w) : ℝ) = 0 := by
  rw [(hB06.2 g).2 w, empty]
  simp
