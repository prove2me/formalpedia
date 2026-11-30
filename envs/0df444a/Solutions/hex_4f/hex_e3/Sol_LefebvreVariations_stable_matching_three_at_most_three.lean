-- Prove2me | solution 1 for LefebvreVariations.stable_matching_three_at_most_three
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T00:19:59.827111+00:00
-- url     : https://prove2.me/submissions/95bbb861-076c-4dc6-8461-86d8481b397e

import Mathlib

namespace SMN

def PT : List (List ℕ) := [[0,1,2],[0,2,1],[1,0,2],[2,0,1],[1,2,0],[2,1,0]]
def PI : List (List ℕ) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def P (k i : ℕ) : ℕ := (PT.getD k []).getD i 0
def Pinv (k i : ℕ) : ℕ := (PI.getD k []).getD i 0

def L : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2]

def code (π : Equiv.Perm (Fin 3)) : ℕ := L.idxOf π

lemma code_spec : ∀ π : Equiv.Perm (Fin 3), code π < 6 ∧
    ∀ i : Fin 3, (π i).val = P (code π) i.val ∧ (π.symm i).val = Pinv (code π) i.val := by
  decide

lemma code_inj (π π' : Equiv.Perm (Fin 3)) (h : code π = code π') : π = π' := by
  ext i
  rw [(code_spec π).2 i |>.1, (code_spec π').2 i |>.1, h]

def condN (A D : ℕ → ℕ) (s m w : ℕ) : Bool :=
  w == P s m || !(decide (P (A m) w < P (A m) (P s m)) && decide (P (D w) m < P (D w) (Pinv s w)))

def stabN (A D : ℕ → ℕ) (s : ℕ) : Bool :=
  (List.range 3).all fun m => (List.range 3).all fun w => condN A D s m w

def cnt (a b c d e f : ℕ) : ℕ :=
  ((List.range 6).filter (stabN (fun m => [a, b, c].getD m 0) (fun w => [d, e, f].getD w 0))).length

lemma key : (List.range 6).all (fun b => (List.range 6).all fun c => (List.range 6).all fun d =>
    (List.range 6).all fun e => (List.range 6).all fun f => decide (cnt 0 b c d e f ≤ 3)) = true := by
  decide +kernel

def stab (mp wp : Fin 3 → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ m w, w ≠ σ m → ¬ (mp m w < mp m (σ m) ∧ wp w m < wp w (σ.symm w))

def Ac (mp : Fin 3 → Equiv.Perm (Fin 3)) : ℕ → ℕ := fun m => [code (mp 0), code (mp 1), code (mp 2)].getD m 0

lemma Ac_spec (mp : Fin 3 → Equiv.Perm (Fin 3)) (m : Fin 3) : Ac mp m.val = code (mp m) := by
  fin_cases m <;> rfl

lemma stab_N (mp wp : Fin 3 → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) (h : stab mp wp σ) :
    stabN (Ac mp) (Ac wp) (code σ) = true := by
  simp only [stabN, List.all_eq_true, List.mem_range]
  intro m hm w hw
  have key := h ⟨m, hm⟩ ⟨w, hw⟩
  simp only [condN, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  have e1 := Ac_spec mp ⟨m, hm⟩
  have e2 := Ac_spec wp ⟨w, hw⟩
  simp only at e1 e2
  rw [e1, e2]
  have hs := (code_spec σ).2 ⟨m, hm⟩
  have hsi := (code_spec σ).2 ⟨w, hw⟩
  have hm1 := (code_spec (mp ⟨m, hm⟩)).2 ⟨w, hw⟩
  have hm2 := (code_spec (mp ⟨m, hm⟩)).2 (σ ⟨m, hm⟩)
  have hw1 := (code_spec (wp ⟨w, hw⟩)).2 ⟨m, hm⟩
  have hw2 := (code_spec (wp ⟨w, hw⟩)).2 (σ.symm ⟨w, hw⟩)
  simp only at hs hsi hm1 hm2 hw1 hw2
  rw [← hs.1, ← hm1.1, ← hsi.2, ← hw1.1, ← hm2.1, ← hw2.1]
  by_cases hne : (⟨w, hw⟩ : Fin 3) = σ ⟨m, hm⟩
  · left; rw [← hne]
  · right
    have := key hne
    rw [Fin.lt_def, Fin.lt_def] at this
    tauto

lemma stab_relabel (mp wp : Fin 3 → Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (h : stab mp wp σ) :
    stab (fun m => π.symm.trans (mp m)) (fun w => wp (π.symm w)) (σ.trans π) := by
  intro m w' hne
  have := h m (π.symm w') (by
    intro hc; apply hne; rw [Equiv.trans_apply, ← hc]; simp)
  simpa [Equiv.trans_apply] using this

theorem bound (mp wp : Fin 3 → Equiv.Perm (Fin 3)) :
    {σ : Equiv.Perm (Fin 3) | stab mp wp σ}.ncard ≤ 3 := by
  set π := mp 0
  set mp' : Fin 3 → Equiv.Perm (Fin 3) := fun m => π.symm.trans (mp m)
  set wp' : Fin 3 → Equiv.Perm (Fin 3) := fun w => wp (π.symm w)
  have h0 : code (mp' 0) = 0 := by
    have : mp' 0 = 1 := by ext i; simp [mp', π]
    rw [this]; rfl
  set t := ((List.range 6).filter (stabN (Ac mp') (Ac wp'))).toFinset
  have hmap : ∀ σ ∈ {σ : Equiv.Perm (Fin 3) | stab mp wp σ}, code (σ.trans π) ∈ (t : Set ℕ) := by
    intro σ hσ
    simp only [t, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨(code_spec _).1, stab_N _ _ _ (stab_relabel mp wp π σ hσ)⟩
  have hinj : Set.InjOn (fun σ => code (σ.trans π)) {σ : Equiv.Perm (Fin 3) | stab mp wp σ} := by
    intro σ _ σ' _ h
    have := code_inj _ _ h
    ext i
    have := congrArg (fun τ : Equiv.Perm (Fin 3) => π.symm (τ i)) this
    simp at this
    rw [this]
  calc _ ≤ (t : Set ℕ).ncard := Set.ncard_le_ncard_of_injOn _ hmap hinj (Finset.finite_toSet _)
    _ = t.card := Set.ncard_coe_finset _
    _ ≤ ((List.range 6).filter (stabN (Ac mp') (Ac wp'))).length := List.toFinset_card_le _
    _ ≤ 3 := by
      have hk := key
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hk
      have hA : Ac mp' = fun m => [0, code (mp' 1), code (mp' 2)].getD m 0 := by
        funext m; simp only [Ac, h0]
      have hD : Ac wp' = fun w => [code (wp' 0), code (wp' 1), code (wp' 2)].getD w 0 := rfl
      rw [hA, hD]
      exact hk _ (code_spec _).1 _ (code_spec _).1 _ (code_spec _).1 _ (code_spec _).1 _ (code_spec _).1

end SMN

theorem solution (mp wp : Fin 3 → Equiv.Perm (Fin 3)) :
    {σ : Equiv.Perm (Fin 3) | ∀ m w, w ≠ σ m →
        ¬ (mp m w < mp m (σ m) ∧ wp w m < wp w (σ.symm w))}.ncard ≤ 3 :=
  SMN.bound mp wp
