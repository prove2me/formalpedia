-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.delCopyCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:25:10.477829+00:00
-- url     : https://prove2.me/submissions/1a9e83ec-487f-4ef3-8a95-d88d7c6ce779

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
theorem _root_.solution (s : ArithmeticState) (tail hole : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h21 : s.nr 21 = tail) (h22 : s.nr 22 = hole) (h23 : s.nr 23 = 1) :
    ∃ s1, (arithmeticStep delCopyCode)^[18] s = s1 ∧
      s1.pc = 18 ∧ s1.halted = false ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      (∀ r < 21, s1.rr r = s.rr r) ∧ (∀ r, 22 ≤ r → s1.rr r = s.rr r) ∧
      s1.nr 20 = s.nr 20 ∧ s1.nr 23 = 1 ∧
      s1.rm = Function.update s.rm hole (s.rm tail) ∧
      s1.nm = Function.update (Function.update (Function.update s.nm
        (3 * hole + 1) (s.nm (3 * tail + 1)))
        (3 * hole + 2) (s.nm (3 * tail + 2)))
        (3 * hole + 3) (s.nm (3 * tail + 3)) := by
  refine ⟨_, rfl, ?_⟩
  have ht1 : tail + tail + tail + 1 = 3 * tail + 1 := by omega
  have ht2 : 3 * tail + 1 + 1 = 3 * tail + 2 := by omega
  have ht3 : 3 * tail + 1 + 1 + 1 = 3 * tail + 3 := by omega
  have hh1 : hole + hole + hole + 1 = 3 * hole + 1 := by omega
  have hh2 : 3 * hole + 1 + 1 = 3 * hole + 2 := by omega
  have hh3 : 3 * hole + 1 + 1 + 1 = 3 * hole + 3 := by omega
  have hrun : (arithmeticStep delCopyCode)^[18] s =
      {s with
        pc := 18
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s.nr
          29 (tail + tail)) 29 (tail + tail + tail)) 29 (3 * tail + 1)) 30 (s.nm (3 * tail + 1)))
          29 (3 * tail + 2)) 31 (s.nm (3 * tail + 2))) 29 (3 * tail + 3)) 32 (s.nm (3 * tail + 3)))
          33 (hole + hole)) 33 (hole + hole + hole)) 33 (3 * hole + 1)) 33 (3 * hole + 2))
          33 (3 * hole + 3)
        rr := Function.update s.rr 21 (s.rm tail)
        rm := Function.update s.rm hole (s.rm tail)
        nm := Function.update (Function.update (Function.update s.nm
          (3 * hole + 1) (s.nm (3 * tail + 1)))
          (3 * hole + 2) (s.nm (3 * tail + 2)))
          (3 * hole + 3) (s.nm (3 * tail + 3))} := by
    simp [Function.iterate_succ_apply', arithmeticStep, delCopyCode, hpc, hh,
      h21, h22, h23, ht1, ht2, ht3, hh1, hh2, hh3]
  rw [hrun]
  refine ⟨rfl, hh, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, rfl, rfl⟩
  · simp [Function.update_apply, (show r ≠ 29 by omega), (show r ≠ 30 by omega),
      (show r ≠ 31 by omega), (show r ≠ 32 by omega), (show r ≠ 33 by omega)]
  · simp [Function.update_apply, (show r ≠ 29 by omega), (show r ≠ 30 by omega),
      (show r ≠ 31 by omega), (show r ≠ 32 by omega), (show r ≠ 33 by omega)]
  · simp [Function.update_apply, (show r ≠ 21 by omega)]
  · simp [Function.update_apply, (show r ≠ 21 by omega)]
  · simp [Function.update_apply]
  · simp [Function.update_apply, h23]

end AdaptiveRefresh.Main.RAMImplementation


