-- Prove2me | solution 1 for SRAudit.TwoPhase.Supplement.theorem_H_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:43.047593+00:00
-- url     : https://prove2.me/submissions/06609c43-4a48-4cbe-96fa-005e561f1805

import Mathlib
import Definitions.hex_25.hex_8a.Def_SRAudit_TwoPhase_Setting
import Definitions.hex_83.hex_4b.Def_SRAudit_TwoPhase_Supplement_GeneralNetwork

open SRAudit
open SRAudit.TwoPhase
open SRAudit.TwoPhase.Supplement

open SRAudit.TwoPhase

theorem solution {V : Type} [DecidableEq V] (c : V) (P : Params) (hP : P.Standing)
    (π : GNet V → ℝ) :
    ∃ ξ : HPolicy V c, IsOptimalH P π ξ ∧
      (∀ (γ : HState V c) (i : V), ξ γ = .ar i →
        P.a + P.u * P.r ≤ P.u * P.w * P.z ∧
        (∀ j ∈ γ.U, QstarH P π γ (.ar j) = VstarH P π γ ∧
          ((γ.vet j).U.Nonempty → ∃ k, ξ (γ.vet j) = .ar k))) ∧
      (∀ γ : HState V c, ξ γ = .pp → γ.U.Nonempty →
        P.u * P.w * P.z ≤ P.a + P.u * P.r) := by
          classical
          let C := P.a + P.u * P.r
          let B := P.u * P.w * P.z
          let f : HState V c → ℝ := VstarH P π
          let R := fun γ : HState V c => π γ.g - (γ.U.card : ℝ) * C
          have hC : 0 ≤ C := add_nonneg hP.1 (mul_nonneg hP.2.2.1.le hP.2.1)
          have hu : 0 ≤ P.u := hP.2.2.1.le
          have hq : 0 ≤ 1 - P.u := sub_nonneg.mpr hP.2.2.2.1.le
          have hbound : ∀ (γ : HState V c) (x : HAction V), HAdmissible γ x →
              QstarH P π γ x ≤ f γ := by
            intro γ x hx
            change QstarH P π γ x ≤ VstarH P π γ
            rw [VstarH.eq_def]
            by_cases hn : γ.U.Nonempty
            · rw [dif_pos hn]
              cases x with
              | pp => exact le_max_left _ _
              | ar i =>
                have hi : i ∈ γ.U := hx
                simp only [QstarH, if_pos hi]
                apply le_trans ?_ (le_max_right _ _)
                apply le_trans ?_ (Finset.le_sup' _ (Finset.mem_attach _ ⟨i, hi⟩))
                exact le_max_left _ _
              | ad i =>
                have hi : i ∈ γ.U := hx
                simp only [QstarH, if_pos hi]
                apply le_trans ?_ (le_max_right _ _)
                apply le_trans ?_ (Finset.le_sup' _ (Finset.mem_attach _ ⟨i, hi⟩))
                exact le_max_right _ _
            · rw [dif_neg hn]
              cases x with
              | pp => exact le_rfl
              | ar i => exact False.elim (hn ⟨i, hx⟩)
              | ad i => exact False.elim (hn ⟨i, hx⟩)
          have harg : ∀ γ : HState V c, ∃ x, HAdmissible γ x ∧ QstarH P π γ x = f γ := by
            intro γ
            by_cases hn : γ.U.Nonempty
            · have he := VstarH.eq_def P π γ
              rw [dif_pos hn] at he
              by_cases hp : f γ = ppValueH P π γ
              · exact ⟨.pp, trivial, hp.symm⟩
              · obtain ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' (by simpa using hn : γ.U.attach.Nonempty)
                  (fun i => max (-P.a - P.u * P.r + f (γ.vet i.val))
                    (-P.a + (1 - P.u) * f (γ.vet i.val) + P.u * f (γ.drop i.val)))
                have he' : f γ = max (-P.a - P.u * P.r + f (γ.vet i.val))
                    (-P.a + (1 - P.u) * f (γ.vet i.val) + P.u * f (γ.drop i.val)) := by
                  have hs : ppValueH P π γ ≤ γ.U.attach.sup'
                      (by simpa using hn) (fun i => max (-P.a - P.u * P.r + f (γ.vet i.val))
                        (-P.a + (1 - P.u) * f (γ.vet i.val) + P.u * f (γ.drop i.val))) := by
                    by_contra hh
                    have hh' := max_eq_left (le_of_not_ge hh)
                    exact hp (he.trans hh')
                  exact (he.trans (max_eq_right hs)).trans hm
                rcases le_total (-P.a - P.u * P.r + f (γ.vet i.val))
                    (-P.a + (1 - P.u) * f (γ.vet i.val) + P.u * f (γ.drop i.val)) with hl | hl
                · refine ⟨.ad i.val, i.property, ?_⟩
                  simpa only [QstarH, if_pos i.property, max_eq_right hl] using he'.symm
                · refine ⟨.ar i.val, i.property, ?_⟩
                  simpa only [QstarH, if_pos i.property, max_eq_left hl] using he'.symm
            · refine ⟨.pp, trivial, ?_⟩
              have he := VstarH.eq_def P π γ
              simpa only [dif_neg hn, QstarH] using he.symm
          have har : ∀ (γ : HState V c) (i : V), i ∈ γ.U →
              -C + f (γ.vet i) ≤ f γ := by
            intro γ i hi
            have hh := hbound γ (.ar i) hi
            simpa only [QstarH, if_pos hi, C, neg_add_rev, sub_eq_add_neg,
              add_assoc, add_comm, add_left_comm] using hh
          have had : ∀ (γ : HState V c) (i : V), i ∈ γ.U →
              -P.a + (1 - P.u) * f (γ.vet i) + P.u * f (γ.drop i) ≤ f γ := by
            intro γ i hi
            exact (by simpa only [QstarH, if_pos hi] using hbound γ (.ad i) hi)
          have hpp : ∀ γ : HState V c, ppValueH P π γ ≤ f γ := fun γ => hbound γ .pp trivial
          have hcard : ∀ (γ : HState V c) (i : V), i ∈ γ.U →
              ((γ.vet i).U.card : ℝ) + 1 = γ.U.card := by
            intro γ i hi
            exact_mod_cast (Finset.card_erase_add_one hi)
          have hRvet : ∀ (γ : HState V c) (i : V), i ∈ γ.U →
              -C + R (γ.vet i) = R γ := by
            intro γ i hi
            have hh := hcard γ i hi
            dsimp [R, HState.vet] at *
            nlinarith
          have hR : ∀ γ : HState V c, R γ ≤ f γ := by
            intro γ
            induction hn : γ.U.card using Nat.strong_induction_on generalizing γ with
            | h n ih =>
              by_cases he : γ.U.Nonempty
              · obtain ⟨i, hi⟩ := he
                have hv := ih (γ.vet i).U.card (hn ▸ γ.vet_card_lt i hi) (γ.vet i) rfl
                have ha := har γ i hi
                rw [← hRvet γ i hi]
                linarith
              · have hem : γ.U = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
                have hh := hpp γ
                simpa [R, ppValueH, hem] using hh
          have hvv : ∀ (γ : HState V c) (i j : V), (γ.vet i).vet j = (γ.vet j).vet i := by
            intro γ i j
            simp only [HState.vet, HState.mk.injEq, true_and]
            ext x
            simp only [Finset.mem_erase]
            tauto
          have hvd : ∀ (γ : HState V c) (i j : V), (γ.vet i).drop j = (γ.drop j).vet i := by
            intro γ i j
            simp only [HState.vet, HState.drop, HState.mk.injEq, true_and]
            exact Finset.erase_inter _ _ _
          have hvself : ∀ (γ : HState V c) (i : V), i ∉ γ.U → γ.vet i = γ := by
            intro γ i hi
            cases γ
            simp_all [HState.vet, Finset.erase_eq_of_notMem]
          have hswap : ∀ (γ : HState V c) (i j : V), i ∈ γ.U → j ∈ (γ.vet i).U →
              -C + (-P.a + (1 - P.u) * f ((γ.vet i).vet j) +
                P.u * f ((γ.vet i).drop j)) ≤
                -P.a + (1 - P.u) * f (γ.vet j) + P.u * f (γ.drop j) := by
            intro γ i j hi hj
            have hj' : j ∈ γ.U := Finset.mem_of_mem_erase hj
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have hi' : i ∈ (γ.vet j).U := Finset.mem_erase.mpr ⟨hne, hi⟩
            have h1 := har (γ.vet j) i hi'
            rw [hvv γ j i] at h1
            have h2 : -C + f ((γ.vet i).drop j) ≤ f (γ.drop j) := by
              rw [hvd]
              by_cases hid : i ∈ (γ.drop j).U
              · exact har (γ.drop j) i hid
              · rw [hvself _ _ hid]
                linarith
            have hm1 := mul_le_mul_of_nonneg_left h1 hq
            have hm2 := mul_le_mul_of_nonneg_left h2 hu
            nlinarith
          have hcomp : ∀ (γ : HState V c) (i : V), i ∈ γ.U →
              -C + ppValueH P π (γ.vet i) ≤ ppValueH P π γ ∨
              -C + ppValueH P π (γ.vet i) ≤ R γ := by
            intro γ i hi
            by_cases hc : B ≤ C
            · left
              change -C + (π γ.g - ((γ.vet i).U.card : ℝ) * B) ≤
                π γ.g - (γ.U.card : ℝ) * B
              rw [← hcard γ i hi]
              nlinarith
            · right
              have hpc : ppValueH P π (γ.vet i) ≤ R (γ.vet i) := by
                have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hc)
                  (Nat.cast_nonneg (γ.vet i).U.card : (0 : ℝ) ≤ _)
                change π γ.g - ((γ.vet i).U.card : ℝ) * B ≤
                  π γ.g - ((γ.vet i).U.card : ℝ) * C
                linarith
              rw [← hRvet γ i hi]
              linarith
          have hnormal : ∀ γ : HState V c,
              f γ = ppValueH P π γ ∨ f γ = R γ ∨
              ∃ j ∈ γ.U, f γ = -P.a + (1 - P.u) * f (γ.vet j) + P.u * f (γ.drop j) := by
            intro γ
            induction hn : γ.U.card using Nat.strong_induction_on generalizing γ with
            | h n ih =>
              obtain ⟨x, hx, he⟩ := harg γ
              cases x with
              | pp => exact Or.inl he.symm
              | ad i =>
                have hi : i ∈ γ.U := hx
                right; right
                exact ⟨i, hi, by simpa only [QstarH, if_pos hi] using he.symm⟩
              | ar i =>
                have hi : i ∈ γ.U := hx
                have hei : f γ = -C + f (γ.vet i) := by
                  have hh : -P.a - P.u * P.r = -C := by dsimp [C]; ring
                  simpa only [QstarH, if_pos hi, hh] using he.symm
                have hv := ih (γ.vet i).U.card (hn ▸ γ.vet_card_lt i hi) (γ.vet i) rfl
                rcases hv with hp | hr | ⟨j, hj, hjv⟩
                · rw [hp] at hei
                  rcases hcomp γ i hi with h1 | h2
                  · left
                    exact le_antisymm (by linarith) (hpp γ)
                  · right; left
                    exact le_antisymm (by linarith) (hR γ)
                · right; left
                  rw [hr, hRvet γ i hi] at hei
                  exact hei
                · right; right
                  have hj' : j ∈ γ.U := Finset.mem_of_mem_erase hj
                  refine ⟨j, hj', ?_⟩
                  have hs := hswap γ i j hi hj
                  have hd := had γ j hj'
                  rw [hjv] at hei
                  linarith
          have hRnext : ∀ (γ : HState V c), f γ = R γ → ∀ j ∈ γ.U,
              QstarH P π γ (.ar j) = f γ ∧ f (γ.vet j) = R (γ.vet j) := by
            intro γ he j hj
            have h1 := har γ j hj
            have h2 := hR (γ.vet j)
            have h3 := hRvet γ j hj
            have hv : f (γ.vet j) = R (γ.vet j) := by linarith
            refine ⟨?_, hv⟩
            have hh : -P.a - P.u * P.r = -C := by dsimp [C]; ring
            simp only [QstarH, if_pos hj, hh]
            linarith
          have hppcost : ∀ γ : HState V c, f γ = ppValueH P π γ →
              γ.U.Nonempty → B ≤ C := by
            intro γ he hn
            have h1 := hR γ
            rw [he] at h1
            change π γ.g - (γ.U.card : ℝ) * C ≤ π γ.g - (γ.U.card : ℝ) * B at h1
            have hn' : (0 : ℝ) < γ.U.card := by exact_mod_cast Finset.card_pos.mpr hn
            nlinarith
          let T := fun γ : HState V c => C ≤ B ∧ γ.U.Nonempty ∧ f γ = R γ
          have hcanonical : ∀ γ : HState V c, ∃ x : HAction V,
              HAdmissible γ x ∧ QstarH P π γ x = f γ ∧ ((∃ i, x = .ar i) ↔ T γ) := by
            intro γ
            by_cases ht : T γ
            · obtain ⟨i, hi⟩ := ht.2.1
              refine ⟨.ar i, hi, (hRnext γ ht.2.2 i hi).1, ?_⟩
              exact ⟨fun _ => ht, fun _ => ⟨i, rfl⟩⟩
            · have hn : f γ = ppValueH P π γ ∨
                  ∃ j ∈ γ.U, f γ = -P.a + (1 - P.u) * f (γ.vet j) + P.u * f (γ.drop j) := by
                rcases hnormal γ with hp | hr | hd
                · exact Or.inl hp
                · left
                  by_cases hne : γ.U.Nonempty
                  · have hc : B ≤ C := by
                      by_contra hh
                      exact ht ⟨le_of_not_ge hh, hne, hr⟩
                    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg γ.U.card : (0 : ℝ) ≤ _)
                    have hh : R γ ≤ ppValueH P π γ := by
                      change π γ.g - (γ.U.card : ℝ) * C ≤ π γ.g - (γ.U.card : ℝ) * B
                      linarith
                    exact le_antisymm (hr.le.trans hh) (hpp γ)
                  · have hem := Finset.not_nonempty_iff_eq_empty.mp hne
                    simpa [R, ppValueH, hem] using hr
                · exact Or.inr hd
              rcases hn with hp | ⟨j, hj, hd⟩
              · refine ⟨.pp, trivial, hp.symm, ?_⟩
                constructor
                · rintro ⟨i, he⟩
                  cases he
                · intro hh
                  exact (ht hh).elim
              · refine ⟨.ad j, hj, ?_, ?_⟩
                · simpa only [QstarH, if_pos hj] using hd.symm
                · constructor
                  · rintro ⟨i, he⟩
                    cases he
                  · intro hh
                    exact (ht hh).elim
          choose ξ hξ using hcanonical
          refine ⟨ξ, ⟨fun γ => (hξ γ).1, fun γ => (hξ γ).2.1⟩, ?_, ?_⟩
          · intro γ i he
            have ht : T γ := (hξ γ).2.2.mp ⟨i, he⟩
            refine ⟨ht.1, ?_⟩
            intro j hj
            have hn := hRnext γ ht.2.2 j hj
            refine ⟨hn.1, ?_⟩
            intro hne
            exact (hξ (γ.vet j)).2.2.mpr ⟨ht.1, hne, hn.2⟩
          · intro γ he hn
            have hh := (hξ γ).2.1
            rw [he] at hh
            exact hppcost γ hh.symm hn
