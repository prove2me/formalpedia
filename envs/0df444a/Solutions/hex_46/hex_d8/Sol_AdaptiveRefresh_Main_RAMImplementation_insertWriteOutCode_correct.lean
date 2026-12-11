-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.insertWriteOutCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:29:33.356347+00:00
-- url     : https://prove2.me/submissions/e21298bf-4d6b-47c7-a337-adefa57c1682

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
theorem _root_.solution (b : SampledBases) (s : ArithmeticState)
    (idx k eid u v : ℕ) (wNew : ℝ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h101 : s.nr 101 = b.slotIdxBase) (h102 : s.nr 102 = b.hSlot1Base)
    (h20 : s.nr 20 = idx) (h21 : s.nr 21 = k) (h22 : s.nr 22 = u) (h23 : s.nr 23 = v)
    (h24 : s.nr 24 = 1) (h27 : s.nr 27 = eid) (hrr20 : s.rr 20 = wNew) :
    ∃ s1, (arithmeticStep insertWriteOutCode)^[17] s = s1 ∧
      s1.pc = 17 ∧ s1.halted = false ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 22 = u ∧ s1.nr 23 = v ∧ s1.nr 24 = 1 ∧
      s1.rm = Function.update s.rm k wNew ∧
      s1.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm 0 (k + 1)) (b.slotIdxBase + k) idx) (b.hSlot1Base + idx) (k + 1))
        (3 * k + 1) eid) (3 * k + 2) u) (3 * k + 3) v := by
  refine ⟨_, rfl, ?_⟩
  have hk3_1 : k + k + k + 1 = 3 * k + 1 := by omega
  have hk3_2 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
  have hk3_3 : 3 * k + 1 + 1 + 1 = 3 * k + 3 := by omega
  have hrun : (arithmeticStep insertWriteOutCode)^[17] s =
      {s with
        pc := 17
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          s.nr 28 (k + 1)) 29 (k + k)) 29 (k + k + k)) 29 (k + k + k + 1)) 30 b.slotIdxBase)
          30 (b.slotIdxBase + k)) 31 b.hSlot1Base) 31 (b.hSlot1Base + idx))
          29 (k + k + k + 1 + 1)) 29 (k + k + k + 1 + 1 + 1)
        rm := Function.update s.rm k wNew
        nm := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update s.nm 0 (k + 1)) (b.slotIdxBase + k) idx) (b.hSlot1Base + idx) (k + 1))
          (3 * k + 1) eid) (3 * k + 2) u) (3 * k + 3) v} := by
    simp [Function.iterate_succ_apply', arithmeticStep, insertWriteOutCode, hpc, hh, h0,
      h101, h102, h20, h21, h22, h23, h24, h27, hrr20, hk3_1, hk3_2, hk3_3]
  rw [hrun]
  refine ⟨rfl, hh, rfl, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [Function.update_apply, (show r ≠ 28 by omega), (show r ≠ 29 by omega),
      (show r ≠ 30 by omega), (show r ≠ 31 by omega)]
  · simp [Function.update_apply, (show r ≠ 28 by omega), (show r ≠ 29 by omega),
      (show r ≠ 30 by omega), (show r ≠ 31 by omega)]
  · simp [Function.update_apply, h20]
  · simp [Function.update_apply, h22]
  · simp [Function.update_apply, h23]
  · simp [Function.update_apply, h24]

end AdaptiveRefresh.Main.RAMImplementation


