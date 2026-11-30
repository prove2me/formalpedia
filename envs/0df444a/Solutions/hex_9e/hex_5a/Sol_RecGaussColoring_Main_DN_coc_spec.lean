-- Prove2me | solution 1 for RecGaussColoring.Main.DN.coc_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:28:56.638837+00:00
-- url     : https://prove2.me/submissions/48ced89c-492d-4800-a631-75f01898d259

import Theorems.hex_23.hex_0d.Thm_RecGaussColoring_Main_DN_mc_test_spec

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN.DN2

open RecGaussColoring.Main RecGaussColoring.Main.DN

section
variable {I : Graph3}

theorem firstIn_some {p : Fin I.n → Prop} {x : Fin I.n} (h : firstIn I p = some x) : p x := by
  unfold firstIn at h
  have := List.find?_some h
  simpa using this

theorem firstIn_none {p : Fin I.n → Prop} (h : firstIn I p = none) (x : Fin I.n) : ¬ p x := by
  unfold firstIn at h
  rw [List.find?_eq_none] at h
  have := h x (List.mem_finRange x)
  simpa using this

theorem mem_nb {v x : Fin I.n} : x ∈ nb I v ↔ I.G.Adj v x := by
  simp [nb, nbIn]

theorem mem_nbIn {Y : Finset (Fin I.n)} {v x : Fin I.n} : x ∈ nbIn I Y v ↔ x ∈ Y ∧ I.G.Adj v x := by
  simp [nbIn]

theorem mem_nbSetIn {Y X : Finset (Fin I.n)} {y : Fin I.n} :
    y ∈ nbSetIn I Y X ↔ y ∈ Y ∧ ∃ x ∈ X, I.G.Adj x y := by
  simp [nbSetIn]

variable (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n))

theorem step_mono {X Y : Finset (Fin I.n)} (h : cocStep I P r0 S T X Y = CCStep.done CCRes.mono) :
    S ⊆ X := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · exact hS
  · rw [if_neg hS] at h
    split at h
    · split at h <;> simp_all
    · split at h
      · split at h <;> simp_all
      · simp_all

theorem step_cut {X Y X0 Y0 : Finset (Fin I.n)}
    (h : cocStep I P r0 S T X Y = CCStep.done (CCRes.cut X0 Y0)) :
    X0 = X ∧ Y0 = Y ∧ ¬ S ⊆ X ∧ (∀ s ∈ S, s ∉ X → deg I Y s < P.psi I.n) ∧
      (∀ t' ∈ T, t' ∉ Y → (nbSetIn I Y (nbIn I (nb I r0) t')).card < P.psi I.n) := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · rw [if_pos hS] at h; simp at h
  · rw [if_neg hS] at h
    split at h
    · split at h <;> simp_all
    · rename_i hf1
      split at h
      · split at h <;> simp_all
      · rename_i hf2
        simp only [CCStep.done.injEq, CCRes.cut.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, rfl, hS, ?_, ?_⟩
        · intro s hs hsX
          have := firstIn_none hf1 s
          push Not at this
          exact this hs hsX
        · intro t' ht hty
          have := firstIn_none hf2 t'
          push Not at this
          exact this ht hty

theorem step_prog {X Y : Finset (Fin I.n)} {out : List ℤ}
    (h : cocStep I P r0 S T X Y = CCStep.done (CCRes.prog out)) :
    ∃ W, mcTest I P W = MCRes.prog out := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · rw [if_pos hS] at h; simp at h
  · rw [if_neg hS] at h
    split at h
    · split at h
      · rename_i hm; simp only [CCStep.done.injEq, CCRes.prog.injEq] at h; subst h; exact ⟨_, hm⟩
      · simp at h
      · simp at h
    · split at h
      · split at h
        · rename_i hm; simp only [CCStep.done.injEq, CCRes.prog.injEq] at h; subst h; exact ⟨_, hm⟩
        · simp at h
        · simp at h
      · simp at h

theorem step_fail {X Y : Finset (Fin I.n)}
    (h : cocStep I P r0 S T X Y = CCStep.done CCRes.fail) :
    ∃ W : Finset (Fin I.n), P.psi I.n ≤ W.card ∧ mcTest I P W = MCRes.unknown := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · rw [if_pos hS] at h; simp at h
  · rw [if_neg hS] at h
    split at h
    · rename_i s hf
      have hp := firstIn_some hf
      split at h
      · simp at h
      · simp at h
      · rename_i hm; exact ⟨_, hp.2.2, hm⟩
    · split at h
      · rename_i t hf
        have hp := firstIn_some hf
        split at h
        · simp at h
        · simp at h
        · rename_i hm; exact ⟨_, hp.2.2, hm⟩
      · simp at h

theorem step_cont {X Y X' Y' : Finset (Fin I.n)}
    (h : cocStep I P r0 S T X Y = CCStep.cont X' Y') :
    (∃ s, s ∈ S ∧ s ∉ X ∧ P.psi I.n ≤ deg I Y s ∧ mcTest I P (nbIn I Y s) = MCRes.multi ∧
        X' = insert s X ∧ Y' = Y ∪ nbIn I T s) ∨
    (∃ t', t' ∈ T ∧ t' ∉ Y ∧ P.psi I.n ≤ (nbSetIn I Y (nbIn I (nb I r0) t')).card ∧
        mcTest I P (nbSetIn I Y (nbIn I (nb I r0) t')) = MCRes.multi ∧ X' = X ∧ Y' = insert t' Y) := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · rw [if_pos hS] at h; simp at h
  · rw [if_neg hS] at h
    split at h
    · rename_i s hf
      have hp := firstIn_some hf
      split at h
      · simp at h
      · rename_i hm
        simp only [CCStep.cont.injEq] at h
        exact Or.inl ⟨s, hp.1, hp.2.1, hp.2.2, hm, h.1.symm, h.2.symm⟩
      · simp at h
    · split at h
      · rename_i t hf
        have hp := firstIn_some hf
        split at h
        · simp at h
        · rename_i hm
          simp only [CCStep.cont.injEq] at h
          exact Or.inr ⟨t, hp.1, hp.2.1, hp.2.2, hm, h.1.symm, h.2.symm⟩
        · simp at h
      · simp at h

/-- Generic invariant induction for `cocLoop`. -/
theorem loop_induct (Inv : Finset (Fin I.n) → Finset (Fin I.n) → Prop) (Q : CCRes I → Prop)
    (hcont : ∀ X Y X' Y', Inv X Y → cocStep I P r0 S T X Y = CCStep.cont X' Y' → Inv X' Y')
    (hdone : ∀ X Y r, Inv X Y → cocStep I P r0 S T X Y = CCStep.done r → Q r)
    (hfail : Q CCRes.fail) :
    ∀ f X Y, Inv X Y → Q (cocLoop I P r0 S T f X Y) := by
  intro f
  induction f with
  | zero => intro X Y _; simpa [cocLoop] using hfail
  | succ f ih =>
    intro X Y hI
    unfold cocLoop
    split
    · rename_i r hr; exact hdone X Y r hI hr
    · rename_i X' Y' hr; exact ih X' Y' (hcont X Y X' Y' hI hr)

theorem fin3_a (A B c d : Fin 3) (hab : A ≠ B) (hcA : c ≠ A) (hcB : c ≠ B) (hdc : d ≠ c) :
    d = A ∨ d = B := by revert A B c d; decide

theorem fin3_b (A B y1 y2 s : Fin 3) (hab : A ≠ B) (h1 : y1 = A ∨ y1 = B) (h2 : y2 = A ∨ y2 = B)
    (h12 : y1 ≠ y2) (hs1 : s ≠ y1) (hs2 : s ≠ y2) : s ≠ A ∧ s ≠ B := by
  revert A B y1 y2 s; decide

theorem fin3_c (A B c w z : Fin 3) (hab : A ≠ B) (hcA : c ≠ A) (hcB : c ≠ B) (hwB : w ≠ B)
    (hwc : w ≠ c) (hzw : z ≠ w) (hz : z = A ∨ z = B) : z = B := by
  have := A.isLt; have := B.isLt; have := c.isLt; have := w.isLt; have := z.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

theorem fin3_d (A B x y : Fin 3) (hab : A ≠ B) (hxA : x ≠ A) (hxB : x ≠ B) (hyA : y ≠ A)
    (hyB : y ≠ B) : x = y := by revert A B x y; decide

end

theorem coc_spec' (P : Prm) (I : Graph3) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (t : Fin I.n) :
    (S ⊆ nb I r0 → cutOrColor I P r0 S T t = CCRes.mono →
      ∀ color : Fin I.n → Fin 3, (∀ i j, I.G.Adj i j → color i ≠ color j) → color t ≠ color r0 →
        ∀ x ∈ S, ∀ y ∈ S, color x = color y) ∧
    (∀ X Y, cutOrColor I P r0 S T t = CCRes.cut X Y →
      nbIn I S t ⊆ X ∧ X ⊆ S ∧ ¬ S ⊆ X ∧ Y ⊆ T ∧ nbSetIn I T X ⊆ Y ∧
      (∀ s ∈ S, s ∉ X → deg I Y s < P.psi I.n) ∧
      (∀ t' ∈ T, t' ∉ Y → (nbSetIn I Y (nbIn I (nb I r0) t')).card < P.psi I.n)) ∧
    (1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n → cutOrColor I P r0 S T t ≠ CCRes.fail) := by
  have MC := mc_test_spec P I
  refine ⟨?_, ?_, ?_⟩
  · -- monochromatic soundness
    intro hSr hmono color hcol htr
    set A := color t
    set B := color r0
    let Inv : Finset (Fin I.n) → Finset (Fin I.n) → Prop := fun X Y =>
      (∀ x ∈ X, color x ≠ A ∧ color x ≠ B) ∧ (∀ y ∈ Y, color y = A ∨ color y = B)
    let Q : CCRes I → Prop := fun r => r = CCRes.mono → ∀ x ∈ S, color x ≠ A ∧ color x ≠ B
    have key := loop_induct P r0 S T Inv Q ?_ ?_ ?_ (2 * I.n + 2) (nbIn I S t)
      (nbSetIn I T (nbIn I S t)) ?_
    · intro x hx y hy
      have hx' := key hmono x hx
      have hy' := key hmono y hy
      exact fin3_d A B _ _ htr hx'.1 hx'.2 hy'.1 hy'.2
    · intro X Y X' Y' hI hst
      rcases step_cont P r0 S T hst with ⟨s, hsS, hsX, _, hm, rfl, rfl⟩ | ⟨t', ht', htY, _, hm, rfl, rfl⟩
      · obtain ⟨y1, hy1, y2, hy2, hne⟩ := (MC (nbIn I Y s)).2.1 hm color hcol
        rw [mem_nbIn] at hy1 hy2
        have hs : color s ≠ A ∧ color s ≠ B :=
          fin3_b A B _ _ _ htr (hI.2 y1 hy1.1) (hI.2 y2 hy2.1) hne
            (hcol _ _ hy1.2) (hcol _ _ hy2.2)
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hs
          · exact hI.1 x hx
        · intro y hy
          rw [Finset.mem_union] at hy
          rcases hy with hy | hy
          · exact hI.2 y hy
          · rw [mem_nbIn] at hy
            exact fin3_a A B (color s) _ htr hs.1 hs.2 ((hcol _ _ hy.2).symm)
      · refine ⟨hI.1, ?_⟩
        intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · by_contra hcon
          push Not at hcon
          obtain ⟨z1, hz1, z2, hz2, hne⟩ := (MC _).2.1 hm color hcol
          have hzB : ∀ z ∈ nbSetIn I Y (nbIn I (nb I r0) y), color z = B := by
            intro z hz
            rw [mem_nbSetIn] at hz
            obtain ⟨hzY, w, hw, hwz⟩ := hz
            rw [mem_nbIn, mem_nb] at hw
            exact fin3_c A B (color y) (color w) (color z) htr hcon.1 hcon.2
              (hcol _ _ hw.1.symm) (hcol _ _ hw.2.symm) (hcol _ _ hwz.symm) (hI.2 z hzY)
          exact hne ((hzB z1 hz1).trans (hzB z2 hz2).symm)
        · exact hI.2 y hy
    · intro X Y r hI hst hr
      subst hr
      have := step_mono P r0 S T hst
      intro x hx
      exact hI.1 x (this hx)
    · intro h; cases h
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_nbIn] at hx
        have hxr : I.G.Adj r0 x := mem_nb.mp (hSr hx.1)
        have h1 := hcol _ _ hx.2
        have h2 := hcol _ _ hxr
        exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
      · intro y hy
        rw [mem_nbSetIn] at hy
        obtain ⟨_, x, hx, hxy⟩ := hy
        rw [mem_nbIn] at hx
        have hxr : I.G.Adj r0 x := mem_nb.mp (hSr hx.1)
        have h1 := hcol _ _ hx.2
        have h2 := hcol _ _ hxr
        exact fin3_a A B (color x) _ htr (fun h => h1 h.symm) (fun h => h2 h.symm)
          (hcol _ _ hxy).symm
  · -- cut properties
    intro X0 Y0 hcut
    let Inv : Finset (Fin I.n) → Finset (Fin I.n) → Prop := fun X Y =>
      nbIn I S t ⊆ X ∧ X ⊆ S ∧ Y ⊆ T ∧ nbSetIn I T X ⊆ Y
    let Q : CCRes I → Prop := fun r => ∀ X Y, r = CCRes.cut X Y →
      nbIn I S t ⊆ X ∧ X ⊆ S ∧ ¬ S ⊆ X ∧ Y ⊆ T ∧ nbSetIn I T X ⊆ Y ∧
      (∀ s ∈ S, s ∉ X → deg I Y s < P.psi I.n) ∧
      (∀ t' ∈ T, t' ∉ Y → (nbSetIn I Y (nbIn I (nb I r0) t')).card < P.psi I.n)
    refine loop_induct P r0 S T Inv Q ?_ ?_ ?_ (2 * I.n + 2) (nbIn I S t)
      (nbSetIn I T (nbIn I S t)) ?_ X0 Y0 hcut
    · intro X Y X' Y' hI hst
      obtain ⟨h1, h2, h3, h4⟩ := hI
      rcases step_cont P r0 S T hst with ⟨s, hsS, hsX, _, _, rfl, rfl⟩ | ⟨t', ht', htY, _, _, rfl, rfl⟩
      · refine ⟨h1.trans (Finset.subset_insert _ _), Finset.insert_subset hsS h2,
          Finset.union_subset h3 (Finset.filter_subset _ _), ?_⟩
        intro y hy
        rw [mem_nbSetIn] at hy
        obtain ⟨hyT, x, hx, hxy⟩ := hy
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_union_right _ (mem_nbIn.mpr ⟨hyT, hxy⟩)
        · exact Finset.mem_union_left _ (h4 (mem_nbSetIn.mpr ⟨hyT, x, hx, hxy⟩))
      · exact ⟨h1, h2, Finset.insert_subset ht' h3, h4.trans (Finset.subset_insert _ _)⟩
    · intro X Y r hI hst X1 Y1 hr
      subst hr
      obtain ⟨rfl, rfl, hS, hs, ht⟩ := step_cut P r0 S T hst
      exact ⟨hI.1, hI.2.1, hS, hI.2.2.1, hI.2.2.2, hs, ht⟩
    · intro X Y h; cases h
    · refine ⟨subset_rfl, Finset.filter_subset _ _, Finset.filter_subset _ _, subset_rfl⟩
  · -- no failure
    intro hpsi hkk hfail
    have hstepok : ∀ X Y, cocStep I P r0 S T X Y ≠ CCStep.done CCRes.fail := by
      intro X Y hst
      obtain ⟨W, hW, hm⟩ := step_fail P r0 S T hst
      exact (MC W).2.2 hW hpsi hkk hm
    have main : ∀ f X Y, 2 * I.n + 1 ≤ f + X.card + Y.card → cocLoop I P r0 S T f X Y ≠ CCRes.fail := by
      intro f
      induction f with
      | zero =>
        intro X Y hf
        have hX : X.card ≤ I.n := by simpa using Finset.card_le_univ X
        have hY : Y.card ≤ I.n := by simpa using Finset.card_le_univ Y
        omega
      | succ f ih =>
        intro X Y hf
        unfold cocLoop
        split
        · rename_i r hr
          intro hr'
          subst hr'
          exact hstepok X Y hr
        · rename_i X' Y' hr
          apply ih
          rcases step_cont P r0 S T hr with ⟨s, _, hsX, _, _, rfl, rfl⟩ | ⟨t', _, htY, _, _, rfl, rfl⟩
          · rw [Finset.card_insert_of_notMem hsX]
            have := Finset.card_le_card (Finset.subset_union_left (s₁ := Y) (s₂ := nbIn I T s))
            omega
          · rw [Finset.card_insert_of_notMem htY]
            omega
    exact main (2 * I.n + 2) _ _ (by omega) hfail

end RecGaussColoring.Main.DN.DN2

open RecGaussColoring.Main RecGaussColoring.Main.DN in
theorem solution (P : Prm) (I : Graph3) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (t : Fin I.n) :
    (S ⊆ nb I r0 → cutOrColor I P r0 S T t = CCRes.mono →
      ∀ color : Fin I.n → Fin 3, (∀ i j, I.G.Adj i j → color i ≠ color j) → color t ≠ color r0 →
        ∀ x ∈ S, ∀ y ∈ S, color x = color y) ∧
    (∀ X Y, cutOrColor I P r0 S T t = CCRes.cut X Y →
      nbIn I S t ⊆ X ∧ X ⊆ S ∧ ¬ S ⊆ X ∧ Y ⊆ T ∧ nbSetIn I T X ⊆ Y ∧
      (∀ s ∈ S, s ∉ X → deg I Y s < P.psi I.n) ∧
      (∀ t' ∈ T, t' ∉ Y → (nbSetIn I Y (nbIn I (nb I r0) t')).card < P.psi I.n)) ∧
    (1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n → cutOrColor I P r0 S T t ≠ CCRes.fail) :=
  RecGaussColoring.Main.DN.DN2.coc_spec' P I r0 S T t
