-- Prove2me | solution 1 for ChachaPolyClear.xchacha_seal_clears_key
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:14:29.897387+00:00
-- url     : https://prove2.me/submissions/b538d998-f2bb-48d6-a2fa-874b008ab400

import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Theorems.hex_e9.hex_b0.Thm_ChachaPolyClear_xchacha_seal_clears_key_false

open Arm64 ChachaPolyCt ChachaPolyClear

theorem solution :
    ¬ (∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
    CallEntry sealAddr 32768 s₁ → CallEntry sealAddr 32768 s₂ →
    SealArgsOk 32768 s₁ → SealArgsOk 32768 s₂ →
    XChachaCtxAt (s₁.regs.read 0) k₁ s₁ → XChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
    Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
    ∀ s₁' s₂' tr₁ tr₂,
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
      ClearedExcept (fun a => InRange (s₁.regs.read 1) (s₁.regs.read 3).toNat a ∨
        InRange (s₁.regs.read 2) 8 a) s₁' s₂') :=
  ChachaPolyClear.xchacha_seal_clears_key_false
