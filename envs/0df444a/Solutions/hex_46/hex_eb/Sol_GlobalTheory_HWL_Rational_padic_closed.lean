-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.padic_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:26.891479+00:00
-- url     : https://prove2.me/submissions/14b4ba82-83c2-473b-a20a-acf320565c2c

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Theorems.hex_3e.hex_e0.Thm_GlobalTheory_HWL_Rational_sat_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
namespace GlobalTheory.HWL.Rational
section Abstract
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
private theorem pow_top_lemma (m : ℕ) (z : E) :
    z ∈ (Ideal.span {(p : E)} ^ m • ⊤ : Submodule E E) ↔ ∃ c, z = (p : E) ^ m * c := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact Iff.rfl
variable {O : Type} [CommRing O] {n : ℕ}
end Abstract
end GlobalTheory.HWL.Rational
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (j : E →+* R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hsep : ∀ x : R, (∀ k : ℕ, ∃ r, x = (p : R) ^ k * r) → x = 0)
    (hs : ∀ (x : E) (y : R), j x = (p : R) * y → ∃ x', x = (p : E) * x')
    (hc : IsAdicComplete (Ideal.span {(p : E)}) E)
    (x : R) (hx : ∀ k : ℕ, ∃ e r, x - j e = (p : R) ^ k * r) : ∃ e, x = j e := by
  choose e r hr using hx
  have hcs : ∀ {m n : ℕ}, m ≤ n →
      e m ≡ e n [SMOD (Ideal.span {(p : E)} ^ m • ⊤ : Submodule E E)] := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, pow_top_lemma]
    exact sat_pow j htf hs m _ (r (m + k) * (p : R) ^ k - r m)
      (by rw [map_sub]; linear_combination hr (m + k) - hr m)
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec hcs
  refine ⟨L, sub_eq_zero.mp (hsep _ fun k => ?_)⟩
  have hk := hL k
  rw [SModEq.sub_mem, pow_top_lemma] at hk
  obtain ⟨c, hc'⟩ := hk
  have hjc := congrArg j hc'
  rw [map_sub, map_mul, map_pow, map_natCast] at hjc
  exact ⟨r k + j c, by linear_combination hr k + hjc⟩
end GlobalTheory.HWL.Rational
