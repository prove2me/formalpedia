-- Prove2me | solution 1 for GlobalTheory.CompactHarm.exists_unique_jointTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:03:52.742978+00:00
-- url     : https://prove2.me/submissions/94e9b73c-bd41-4c47-8641-fc50a968287c

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_1b.hex_7a.Thm_GlobalTheory_CompactHarm_notMem_vars_of_row
import Theorems.hex_73.hex_43.Thm_GlobalTheory_CompactHarm_jointTop_rename
import Theorems.hex_2e.hex_36.Thm_GlobalTheory_CompactHarm_jointTop_restrict
import Theorems.hex_79.hex_48.Thm_GlobalTheory_CompactHarm_exists_unique_base
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompactHarm_mixedWeight_restrict
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (y : Fin l × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (hs : ∀ s, (∃ u, z u = s) ∨ ∃ w, y w = s) (h : p + q ≤ m) (hp : p ≤ k) (hq : q ≤ l)
    (a : Fin k → ℕ) (b : Fin l → ℕ) (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ c : Fin k, p ≤ c → a c = 0) (hb0 : ∀ d : Fin l, q ≤ d → b d = 0) :
    ∃ P₀ : MvPolynomial σ ℂ, P₀ ≠ 0 ∧
      JointTop z y (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) P₀ ∧
      ∀ P, JointTop z y (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) P →
        ∃ r : ℂ, P = r • P₀ := by
  classical
  let f : Var Unit p q (Fin m) → σ := fun v =>
    Sum.elim (fun c => z (Fin.castLE hp c, v.2.2)) (fun d => y (Fin.castLE hq d, v.2.2)) v.2.1
  have hf : Function.Injective f := by
    rintro ⟨⟨⟩, c | c, i⟩ ⟨⟨⟩, d | d, j⟩ e
    · simpa using hz e
    · exact absurd e (hzy _ _)
    · exact absurd e.symm (hzy _ _)
    · simpa using hy e
  obtain ⟨Q₀, hQ0, hQ, hu⟩ := exists_unique_base h (fun c => a (Fin.castLE hp c))
    (fun d => b (Fin.castLE hq d)) (fun _ _ h => ha h) (fun _ _ h => hb h)
  rw [mixedWeight_restrict hp hq a b ha0 hb0] at hQ hu
  have key : ∀ Q, JointTop z y (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d)
      (rename f Q) ↔ JointTop (fun w => xVar () w.1 w.2) (fun w => yVar () w.1 w.2)
        (fun i => (mixedWeight m a b i : ℂ)) (fun c => a (Fin.castLE hp c))
        (fun d => b (Fin.castLE hq d)) Q := fun Q => by
    rw [jointTop_restrict hp hq z y _ _ _ (fun c hc => by simp [ha0 c hc])
      (fun c hc => by simp [hb0 c hc]), ← jointTop_rename f hf]
    · rfl
    · intro c i hc hv
      obtain ⟨⟨⟨⟩, d | d, j⟩, -, e⟩ := Finset.mem_image.1 (vars_rename f Q hv)
      · have := congrArg (fun w => (w.1 : ℕ)) (hz e)
        have := d.2
        simp at *; omega
      · exact hzy _ _ e.symm
    · intro c i hc hv
      obtain ⟨⟨⟨⟩, d | d, j⟩, -, e⟩ := Finset.mem_image.1 (vars_rename f Q hv)
      · exact hzy _ _ e
      · have := congrArg (fun w => (w.1 : ℕ)) (hy e)
        have := d.2
        simp at *; omega
  refine ⟨rename f Q₀, fun e => hQ0 (rename_injective f hf (e.trans (map_zero _).symm)),
    (key _).2 hQ, fun P hP => ?_⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, rename f Q = P := by
    refine exists_rename_eq_of_vars_subset_range P f hf fun s hsv => ?_
    rcases hs s with ⟨⟨c, i⟩, rfl⟩ | ⟨⟨c, i⟩, rfl⟩
    · by_cases hc : p ≤ c
      · exact absurd hsv (notMem_vars_of_row z (by simpa [ha0 c hc] using hP.2.2.2.1 c) i)
      · exact ⟨((), .inl ⟨c, by omega⟩, i), rfl⟩
    · by_cases hc : q ≤ c
      · exact absurd hsv (notMem_vars_of_row y (by simpa [hb0 c hc] using hP.2.2.2.2.2.1 c) i)
      · exact ⟨((), .inr ⟨c, by omega⟩, i), rfl⟩
  obtain ⟨r, rfl⟩ := hu Q ((key Q).1 hP)
  exact ⟨r, map_smul _ _ _⟩
end GlobalTheory.CompactHarm
