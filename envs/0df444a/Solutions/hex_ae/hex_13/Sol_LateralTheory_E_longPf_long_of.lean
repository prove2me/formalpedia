-- Prove2me | solution 1 for LateralTheory.E.longPf.long_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:09.948137+00:00
-- url     : https://prove2.me/submissions/d2df79db-756d-4612-b0b4-88d19b2e297b

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Theorems.hex_f4.hex_f8.Thm_LateralTheory_E_longPf_four_inj
import Theorems.hex_11.hex_81.Thm_LateralTheory_E_longPf_four_surj
import Theorems.hex_93.hex_d4.Thm_LateralTheory_E_longPf_cpull_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf
namespace LateralTheory.E.longPf
theorem _root_.solution (hLES : LES) (hSes : Ses) : LateralTheory.E.CxDescPf.long := by
  intro R _ I _ hI K L _ _ g m N h3 h1
  obtain ⟨d, hex, hnat⟩ := hLES R I hI
  obtain ⟨i, p, w, hse, hn⟩ := hSes R N
  let MainNotions := ShortComplex.mk (i K) (p K) (w K)
  let SL := ShortComplex.mk (i L) (p L) (w L)
  let φ : MainNotions ⟶ SL := ShortComplex.Hom.mk (trm g N) (trm g (N + 1))
    ((CochainComplex.singleFunctor (Shv R) (-((N + 1 : ℕ) : ℤ))).map (g.f (-((N + 1 : ℕ) : ℤ)))) (hn g).1.symm (hn g).2.symm
  have sf : ∀ j x, cpull φ.τ₁ I j (cpull SL.f I j x) = cpull MainNotions.f I j (cpull φ.τ₂ I j x) :=
    fun j x => cpull_sq _ _ _ _ φ.comm₁₂ I j x
  have sg : ∀ j x, cpull φ.τ₂ I j (cpull SL.g I j x) = cpull MainNotions.g I j (cpull φ.τ₃ I j x) :=
    fun j x => cpull_sq _ _ _ _ φ.comm₂₃ I j x
  have inj : ∀ n : ℤ, n + 1 ≤ m → Function.Injective (cpull φ.τ₂ I (n + 1)) := by
    intro n hn
    refine four_inj (d SL (hse L) n) (cpull SL.g I (n + 1)) (cpull SL.f I (n + 1))
      (d MainNotions (hse K) n) (cpull MainNotions.g I (n + 1)) (cpull MainNotions.f I (n + 1))
      (cpull φ.τ₁ I n) (cpull φ.τ₃ I (n + 1)) (cpull φ.τ₂ I (n + 1)) (cpull φ.τ₁ I (n + 1))
      (hex SL (hse L) n).2.2 (hex MainNotions (hse K) n).2.2 (hex SL (hse L) (n + 1)).1
      (fun x => hnat MainNotions SL (hse K) (hse L) φ n x) (sg (n + 1)) (sf (n + 1))
      (h1.1 n (by omega)).2 ?_ ?_
    · rcases lt_or_eq_of_le hn with h | h
      · exact (h3.1 _ h).1
      · rw [h]; exact h3.2
    · rcases lt_or_eq_of_le hn with h | h
      · exact (h1.1 _ h).1
      · rw [h]; exact h1.2
  have surj : ∀ j : ℤ, j < m → Function.Surjective (cpull φ.τ₂ I j) := by
    intro j hj
    refine four_surj (cpull SL.g I j) (cpull SL.f I j) (d SL (hse L) j)
      (cpull MainNotions.g I j) (cpull MainNotions.f I j) (d MainNotions (hse K) j)
      (cpull φ.τ₃ I j) (cpull φ.τ₂ I j) (cpull φ.τ₁ I j) (cpull φ.τ₃ I (j + 1))
      (hex MainNotions (hse K) j).1 (hex SL (hse L) j).2.1 (hex MainNotions (hse K) j).2.1
      (sg j) (sf j) (fun x => hnat MainNotions SL (hse K) (hse L) φ j x)
      (h3.1 j hj).2 (h1.1 j hj).2 ?_
    rcases lt_or_eq_of_le (show j + 1 ≤ m by omega) with h | h
    · exact (h3.1 _ h).1
    · rw [h]; exact h3.2
  have inj' : ∀ j : ℤ, j ≤ m → Function.Injective (cpull φ.τ₂ I j) := by
    intro j hj
    have := inj (j - 1) (by omega)
    rwa [sub_add_cancel] at this
  exact ⟨fun j hj => ⟨inj' j hj.le, surj j hj⟩, inj' m le_rfl⟩
end LateralTheory.E.longPf
