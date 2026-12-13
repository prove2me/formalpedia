-- Prove2me | solution 1 for Arm64Ct.lowEq_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:45:50.46985+00:00
-- url     : https://prove2.me/submissions/2a157ed1-aadf-46e4-941e-93c8b4ed786c

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

/-! ## 2. Low equivalence -/

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  obtain ⟨a, b, c, d, e, f, g, rest⟩ := h
  exact ⟨fun i hi => a i (fun x => hi (m.1 i x)), fun i hi => b i (fun x => hi (m.2.1 i x)),
    fun i hi => c i (fun x => hi (m.2.2.1 i x)), fun hi => d (fun x => hi (m.2.2.2.1 x)), e, f,
    fun x hx => g x (fun y => hx (m.2.2.2.2 x y)), rest⟩

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem lowEq_mono_dev : type_of% @Arm64Ct.PartA.lowEq_mono := @Arm64Ct.PartA.lowEq_mono

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  apply Arm64Ct.DevA.lowEq_mono_dev <;> assumption

end
