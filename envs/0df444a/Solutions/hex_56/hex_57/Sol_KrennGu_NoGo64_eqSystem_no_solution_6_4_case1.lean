-- Prove2me | solution 1 for KrennGu.NoGo64.eqSystem_no_solution_6_4_case1
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T21:33:36.762983+00:00
-- url     : https://prove2.me/submissions/824f76cb-1f67-4994-b5bd-b15307855fe1

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Theorems.hex_33.hex_5f.Thm_KrennGu_NoGo64_eqSystem_no_solution_6_4_pureCore

set_option autoImplicit false

namespace KrennGu.NoGo64

/-- Map any 2-element (or ≤ 2-element) subset `S_act : Finset (Fin 4)` to a pair index `Fin 6`
    containing `S_act` (if `S_act = ∅` or singleton, pick any pair containing it; if `|S_act| = 2`,
    it is the exact pair `S_act`!). -/
lemma exists_pairIdx_superset (s : Finset (Fin 4)) (hs : s.card ≤ 2) :
    ∃ idx : Fin 6, ∀ c : Fin 4, c ∈ s → inPair idx c = true := by
  revert s hs; decide


end KrennGu.NoGo64

open KrennGu KrennGu.NoGo64 in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (hB : ∀ u : Fin 6, ∃ (v_of : Fin 4 ↪ {v : Fin 6 // v ≠ u})
      (w : Fin 6) (_hw_ne : w ≠ u) (_hw_disj : ∀ c, (v_of c).1 ≠ w)
      (S_act : Finset (Fin 4)),
      S_act.card ≤ 2 ∧
      (∀ c : Fin 4, (∀ j a : Fin 4, a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin 4, W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (∀ c : Fin 4, c ∉ S_act →
        (∀ j a : Fin 4, (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
        W (mkEdge u (v_of c).1 c c) ≠ 0) ∧
      (S_act.card = 2 → ∀ j k : Fin 4, (j ∉ S_act ∨ k ∉ S_act) → W (mkEdge u w j k) = 0) ∧
      (S_act.card = 2 → ∀ c ∈ S_act, ∀ j : Fin 4, j ∉ S_act → W (mkEdge u (v_of c).1 j c) = 0) ∧
      ((∀ j k : Fin 4, W (mkEdge u w j k) = 0) → S_act = ∅) ∧
      (S_act.card = 2 ∨ ∀ j k : Fin 4, W (mkEdge u w j k) = 0)) :
    False := by
  classical
  -- Choose S(u) : Fin 6 and v_of(u) : Fin 4 → Fin 6 for every u : Fin 6
  have hchoice : ∀ u : Fin 6, ∃ (su : Fin 6) (vu : Fin 4 → Fin 6),
      ∀ c : Fin 4, inPair su c = false →
        vu c ≠ u ∧
        W (mkEdge u (vu c) c c) ≠ 0 ∧
        (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (vu c) a b) = 0) ∧
        (∀ x ≠ u, x ≠ vu c → ∀ b, W (mkEdge u x c b) = 0) := by
    intro u
    obtain ⟨v_of, w, hw_ne, hw_disj, S_act, hcard, hlock, hpure, hW_w, hW_act, hW0_emp, hcase1⟩ := hB u
    obtain ⟨su, hsu⟩ := exists_pairIdx_superset S_act hcard
    refine ⟨su, fun c => (v_of c).1, fun c hc_false => ?_⟩
    have hc_not : c ∉ S_act := fun hmem => by rw [hsu c hmem] at hc_false; exact Bool.noConfusion hc_false
    obtain ⟨hp_zero, hp_nz⟩ := hpure c hc_not
    refine ⟨(v_of c).2, hp_nz, ?_, ?_⟩
    · intro a b hab
      apply hp_zero a b
      by_contra h
      push Not at h
      exact hab (Prod.ext h.1 h.2)
    · intro x hxu hxv b
      -- Every x ≠ u is either w or (v_of d).1 for some d : Fin 4!
      have hx_cases : x = w ∨ ∃ d : Fin 4, (v_of d).1 = x := by
        by_contra hno
        push Not at hno
        rcases hno with ⟨hxw, hxd⟩
        let lockedSet : Finset (Fin 6) := Finset.univ.image (fun d : Fin 4 => (v_of d).1)
        have hcard_l : lockedSet.card = 4 := by
          rw [Finset.card_image_of_injective _ (fun d1 d2 h => v_of.injective (Subtype.ext h)), Finset.card_fin]
        have hu_nl : u ∉ lockedSet := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨d, _, hd⟩; exact (v_of d).2 hd
        have hw_nl : w ∉ lockedSet := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨d, _, hd⟩; exact hw_disj d hd
        have hx_nl : x ∉ lockedSet := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨d, _, hd⟩; exact hxd d hd
        have hsub : insert x (insert w (insert u lockedSet)) ⊆ (Finset.univ : Finset (Fin 6)) :=
          Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxw, hxu, hx_nl]),
            Finset.card_insert_of_notMem (by simp [hw_ne, hw_nl]),
            Finset.card_insert_of_notMem hu_nl, hcard_l, Finset.card_fin] at hle
        omega
      rcases hx_cases with rfl | ⟨d, rfl⟩
      · rcases hcase1 with hc2 | hW0
        · exact hW_w hc2 c b (Or.inl hc_not)
        · exact hW0 c b
      · have hdc : d ≠ c := fun h => hxv (by rw [h])
        by_cases hd_mem : d ∈ S_act
        · by_cases hbd : b = d
          · rw [hbd]
            rcases hcase1 with hc2 | hW0
            · exact hW_act hc2 d hd_mem c hc_not
            · rw [hW0_emp hW0] at hd_mem; exact absurd hd_mem (Finset.notMem_empty d)
          · exact (hlock d).1 c b hbd
        · exact (hpure d hd_mem).1 c b (Or.inl hdc.symm)
  choose S v_of hpure_all using hchoice
  exact eqSystem_no_solution_6_4_pureCore W hW S v_of hpure_all
