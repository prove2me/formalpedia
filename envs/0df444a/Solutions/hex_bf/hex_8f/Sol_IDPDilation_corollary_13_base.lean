-- Prove2me | solution 1 for IDPDilation.corollary_13_base
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:09:14.881139+00:00
-- url     : https://prove2.me/submissions/1756df08-7836-4188-a141-3ac3ee99b22e

import Theorems.hex_33.hex_f2.Thm_IDPDilation_zero_matrix_idp
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open scoped Pointwise
open FourBlockIP.FPT

theorem dualTD_zero_empty {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) :
    ∀ (d : ℕ) (S : Finset ρ), IDPDilation.DualTDLe A d S → d = 0 → S = ∅ := by
  intro d S h
  induction h with
  | empty d => intro _; rfl
  | split d S T _ _ _ _ _ _ ihS ihT =>
    intro hd
    rw [ihS hd, ihT hd, Finset.empty_union]
  | remove d S i _ _ _ => intro hd; omega

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : IDPDilation.DualTDLe A 0 Finset.univ) (b : Fin m → ℤ) :
    HasIDP (((1 : ℕ) : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
  have hu := dualTD_zero_empty A 0 Finset.univ h rfl
  have hm : m = 0 := by
    have := congrArg Finset.card hu
    simpa using this
  subst hm
  have hA : A = 0 := by ext i; exact i.elim0
  subst hA
  exact IDPDilation.zero_matrix_idp 0 n 1 b
