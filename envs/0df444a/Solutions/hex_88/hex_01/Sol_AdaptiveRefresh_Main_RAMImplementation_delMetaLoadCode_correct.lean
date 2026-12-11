-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.delMetaLoadCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:27:02.470469+00:00
-- url     : https://prove2.me/submissions/11fa6dd9-c945-4013-9e40-89859aa65787

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
theorem _root_.solution (b : SampledBases) (s : ArithmeticState)
    (idx k pos1 movedIdx : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h101 : s.nr 101 = b.slotIdxBase) (h102 : s.nr 102 = b.hSlot1Base)
    (h20 : s.nr 20 = idx)
    (hk : s.nm 0 = k) (hpos : s.nm (b.hSlot1Base + idx) = pos1)
    (hmoved : s.nm (b.slotIdxBase + (k - 1)) = movedIdx) :
    ∃ s1, (arithmeticStep delMetaLoadCode)^[10] s = s1 ∧
      s1.pc = 10 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 21 = k - 1 ∧ s1.nr 22 = pos1 - 1 ∧ s1.nr 23 = 1 ∧
      s1.nr 27 = pos1 ∧ s1.nr 28 = movedIdx ∧
      s1.nr 30 = b.hSlot1Base ∧ s1.nr 31 = b.hSlot1Base + idx ∧ s1.nr 32 = b.slotIdxBase := by
  refine ⟨_, rfl, ?_⟩
  have hrun : (arithmeticStep delMetaLoadCode)^[10] s =
      {s with
        pc := 10
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          s.nr 23 1) 29 k) 21 (k - 1)) 30 b.hSlot1Base) 31 (b.hSlot1Base + idx)) 27 pos1)
          22 (pos1 - 1)) 32 b.slotIdxBase) 33 (b.slotIdxBase + (k - 1))) 28 movedIdx} := by
    simp [Function.iterate_succ_apply', arithmeticStep, delMetaLoadCode, hpc, hh, h0,
      h101, h102, h20, hk, hpos, hmoved]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, (show r ≠ 21 by omega), (show r ≠ 22 by omega),
      (show r ≠ 23 by omega), (show r ≠ 27 by omega), (show r ≠ 28 by omega),
      (show r ≠ 29 by omega), (show r ≠ 30 by omega), (show r ≠ 31 by omega),
      (show r ≠ 32 by omega), (show r ≠ 33 by omega)]
  · simp [Function.update_apply, (show r ≠ 21 by omega), (show r ≠ 22 by omega),
      (show r ≠ 23 by omega), (show r ≠ 27 by omega), (show r ≠ 28 by omega),
      (show r ≠ 29 by omega), (show r ≠ 30 by omega), (show r ≠ 31 by omega),
      (show r ≠ 32 by omega), (show r ≠ 33 by omega)]
  · simp [Function.update_apply, h20]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

end AdaptiveRefresh.Main.RAMImplementation


