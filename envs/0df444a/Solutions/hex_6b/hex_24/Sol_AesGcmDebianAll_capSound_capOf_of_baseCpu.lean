-- Prove2me | solution 1 for AesGcmDebianAll.capSound_capOf_of_baseCpu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:54:09.397171+00:00
-- url     : https://prove2.me/submissions/41f06de0-0341-4a74-a102-0ced4a8da156

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu

namespace AesGcmDebianAll

theorem bitIf_getLsbD (c : Bool) (i j : Nat) :
    (bitIf c i).getLsbD j = (c && decide (j = i) && decide (i < 32)) := by
  unfold bitIf
  cases c
  · simp
  · simp [BitVec.getLsbD_shiftLeft]
    by_cases hj : j < 32 <;> by_cases h : j = i <;> by_cases hi : i < 32 <;> simp_all
    all_goals omega

theorem capSound_capOf_of_baseCpu_dev (cpu : Arm64.V2.Cpu) (hcpu : BaseCpu cpu) :
    CapSound cpu (capOf cpu) := by
  obtain ⟨hfp, has⟩ := hcpu
  have h1 : cpu.hwcap.getLsbD 1 = true := by simpa [Arm64.V2.Cpu.has, Arm64.V2.Hwcap.ASIMD] using has
  have h0 : cpu.hwcap.getLsbD 0 = true := by simpa [Arm64.V2.Cpu.has, Arm64.V2.Hwcap.FP] using hfp
  refine ⟨fun _ => ⟨hfp, has⟩, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
  simp only [capOf, capHw, capModel, BitVec.getLsbD_or, bitIf_getLsbD, h1, if_true,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h <;>
  simp at h <;>
  simp [Arm64.V2.Cpu.has, Arm64.V2.Hwcap.AES, Arm64.V2.Hwcap.PMULL, Arm64.V2.Hwcap.SHA3] <;>
  first | exact h | exact h.1
end AesGcmDebianAll

theorem solution : ∀ (cpu : Arm64.V2.Cpu), AesGcmDebianAll.BaseCpu cpu → AesGcmDebianAll.CapSound cpu (AesGcmDebianAll.capOf cpu) :=
  AesGcmDebianAll.capSound_capOf_of_baseCpu_dev
