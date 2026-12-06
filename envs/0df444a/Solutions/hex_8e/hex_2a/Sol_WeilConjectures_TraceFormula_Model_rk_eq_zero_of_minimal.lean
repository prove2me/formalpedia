-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.rk_eq_zero_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:58:22.733492+00:00
-- url     : https://prove2.me/submissions/8bde6c81-fa61-43f5-aebf-df40a10ac267

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Theorems.hex_47.hex_b5.Thm_WeilConjectures_TraceFormula_Model_not_single_mem_range

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.rk_eq_zero_of_minimal`

Nakayama's lemma (The Stacks Project, Algebra, Lemma 10.20.1, Tag 00DV), applied to a minimal complex. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula
  WeilConjectures.TraceFormula.Minimal

universe u

section Nakayama

variable {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {r : ℕ → ℕ}

/-- **Nakayama** (Stacks 00DV): a bounded minimal complex whose cohomology vanishes beyond `N` has zero ranks beyond
`N`; by descending induction, a nonzero top term would contain a basis vector outside the image of a differential. -/
theorem _root_.solution {C : MatCx (ZMod (ℓ ^ (ν + 1))) r} (hC : IsMinimal C) {M N : ℕ}
    (hM : ∀ i, M < i → r i = 0) (hH : ∀ i, N < i → Subsingleton (C.H i)) :
    ∀ i, N < i → r i = 0 := by
  have key : ∀ m i, N < i → M < i + m → r i = 0 := by
    intro m
    induction m with
    | zero => exact fun i _ h ↦ hM i (by omega)
    | succ m ih =>
      intro i hi him
      have hr1 : r (i + 1) = 0 := ih (i + 1) (by omega) (by omega)
      by_contra hne
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      let a : Fin (r (j + 1)) := ⟨0, Nat.pos_of_ne_zero hne⟩
      have hz : (Pi.single a 1 : Fin (r (j + 1)) → ZMod (ℓ ^ (ν + 1))) ∈ C.cyc (j + 1) := by
        change C.d (j + 1) *ᵥ _ = 0
        have : Subsingleton (Fin (r (j + 1 + 1)) → ZMod (ℓ ^ (ν + 1))) := by
          rw [hr1]; infer_instance
        exact Subsingleton.elim _ _
      have := hH (j + 1) hi
      have hb := (C.cls_eq_zero_iff ⟨_, hz⟩).mp (Subsingleton.elim _ _)
      obtain ⟨y, hy⟩ := hb
      exact not_single_mem_range (hC j) a y hy
  exact fun i hi ↦ key M i hi (by omega)

end Nakayama

end WeilConjectures.TraceFormula.Model
