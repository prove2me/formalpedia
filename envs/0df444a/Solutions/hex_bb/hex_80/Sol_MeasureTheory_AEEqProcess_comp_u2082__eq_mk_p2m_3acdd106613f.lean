-- Prove2me | solution 1 for MeasureTheory.AEEqProcess.comp_u2082__eq_mk_p2m_3acdd106613f
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:50:18.781716+00:00
-- url     : https://prove2.me/submissions/53d4573d-6daa-48a8-afb3-3b2662b15a44

import Definitions.hex_ad.hex_38.Def_SourceProof_3acdd106613f656065eefed0
import Definitions.hex_ea.hex_cb.Def_BrownianMotion_Auxiliary_AEEq_F004
import Definitions.hex_2b.hex_fc.Def_SourceProof_13743e9e268034eea6f30441
import Definitions.hex_f2.hex_6a.Def_SourceProof_a99aa6a0b9c754d143bd0d8f
import Definitions.hex_76.hex_4a.Def_SourceProof_f0ff60d97c6ae6f1255693d9

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishable processes

We build a space of equivalence classes of processes, where two processes are treated as identical
if they are `Indistinguishable`. We form the set of equivalence classes under the relation of
being indistinguishable.
We consider equivalence classes of strongly adapted processes
(or, equivalently, of almost everywhere strongly adapted processes.)

## Notation

* `α →ₚ[μ, 𝓕] β`

## Main statements

* The linear structure of `L⁰` :
  Addition and scalar multiplication are defined on `L⁰` in the natural way, i.e.,
  `[f] + [g] := [f + g]`, `c • [f] := [c • f]`. So defined, `α →ₚ β` inherits the linear structure
  of `β`. For example, if `β` is a module, then `α →ₚ β` is a module over the same ring.

  See `mk_add_mk`, `neg_mk`, `mk_sub`, `smul_mk`,
  `coeFn_add`, `coeFn_neg`, `coeFn_sub`, `coeFn_smul`

* The order structure of `L⁰` :
  `≤` can be defined in a similar way: `[f] ≤ [g]` if `f a ≤ g a` for almost all `a` in domain.
  And `α →ₚ β` inherits the preorder and partial order of `β`.

  TODO: Define `sup` and `inf` on `L⁰` so that it forms a lattice. It seems that `β` must be a
  linear order, since otherwise `f ⊔ g` may not be a measurable function.

## Implementation notes

* `f.cast`:      To find a representative of `f : α →ₚ β`, use the coercion `(f : α → β)`, which
                 is implemented as `f.toFun`.
                 For each operation `op` in `L⁰`, there is a lemma called `coe_fn_op`,
                 characterizing, say, `(f op g : α → β)`.
* `AEEqProcess.mk`:  To construct an `L⁰` function `α →ₚ β` from an almost everywhere strongly
                 measurable function `f : α → β`, use `ae_eq_fun.mk`
* `comp`:        Use `comp g f` to get `[g ∘ f]` from `g : β → γ` and `[f] : α →ₚ γ` when `g` is
                 continuous. Use `compMeasurable` if `g` is only measurable (this requires the
                 target space to be second countable).
* `comp₂`:       Use `comp₂ g f₁ f₂` to get `[fun a ↦ g (f₁ a) (f₂ a)]`.
                 For example, `[f + g]` is `comp₂ (+)`

-/




open Topology Set Filter TopologicalSpace ENNReal EMetric MeasureTheory Function

variable {ι α β γ δ : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
  [Preorder ι] {𝓕 : Filtration ι mα}

open MeasureTheory

section MeasurableSpace

variable [TopologicalSpace β]
variable (𝓕 β)

variable (α)

variable {α β}

end MeasurableSpace

variable [TopologicalSpace δ]

open MeasureTheory.AEEqProcess

section
variable [TopologicalSpace β]

end

variable [TopologicalSpace β] [TopologicalSpace γ]

theorem solution (g : β → γ → δ) (hg : Continuous (uncurry g)) (f₁ : α →ₚ[μ, 𝓕] β)
    (f₂ : α →ₚ[μ, 𝓕] γ) : comp₂ g hg f₁ f₂ = mk (fun t ω => g (f₁ t ω) (f₂ t ω))
      ((_root_.Prove2MeSourceProof.h_13743e9e268034eea6f30441 hg) ((_root_.Prove2MeSourceProof.h_f0ff60d97c6ae6f1255693d9 (_root_.Prove2MeSourceProof.h_a99aa6a0b9c754d143bd0d8f f₁)) (_root_.Prove2MeSourceProof.h_a99aa6a0b9c754d143bd0d8f f₂))) := by
  first
  | exact Prove2MeSourceProof.h_3acdd106613f656065eefed0
  | apply Prove2MeSourceProof.h_3acdd106613f656065eefed0 <;> assumption
