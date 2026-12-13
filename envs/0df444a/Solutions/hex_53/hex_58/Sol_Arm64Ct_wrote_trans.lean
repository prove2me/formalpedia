-- Prove2me | solution 1 for Arm64Ct.wrote_trans
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:44:16.34679+00:00
-- url     : https://prove2.me/submissions/3d4adee5-af37-45c3-a0fe-f3a7a2380b78

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem wrote_trans {A B : BitVec 64 → Prop} {m₁ m₂ m₃ : Memory} (h₁ : Wrote A m₁ m₂)
    (h₂ : Wrote B m₂ m₃) : Wrote (fun x => A x ∨ B x) m₁ m₃ :=
  ⟨fun x => (h₂.perm x).trans (h₁.perm x), fun x => (h₂.vm x).trans (h₁.vm x),
    fun x hx => (h₂.rd x (fun b => hx (Or.inr b))).trans (h₁.rd x (fun a => hx (Or.inl a)))⟩

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem wrote_trans_dev : type_of% @Arm64Ct.PartD.wrote_trans := @Arm64Ct.PartD.wrote_trans

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A B : BitVec 64 → Prop} {m₁ m₂ m₃ : Memory} (h₁ : Wrote A m₁ m₂)
    (h₂ : Wrote B m₂ m₃) : Wrote (fun x => A x ∨ B x) m₁ m₃ := by
  apply Arm64Ct.DevD.wrote_trans_dev <;> assumption

end
