-- Prove2me | solution 1 for RefWPHP.eq_3_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:05:22.90216+00:00
-- url     : https://prove2.me/submissions/cf793935-1f6d-4e9f-83c1-328fee741a2e

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

theorem depth_or_le {V : Type} (l : List (PKFormula V)) (d : ℕ)
    (h : ∀ φ ∈ l, depth φ ≤ d) : depth (or l) ≤ d + 1 := by
  have : ∀ (l : List (PKFormula V)), (∀ φ ∈ l, depth φ ≤ d) →
      (l.map depth).foldr max 0 ≤ d := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (h a (by simp)) (ih fun φ hφ => h φ (by simp [hφ]))
  have h2 := this l h
  simp only [depth]
  simpa [List.attach_map_val] using Nat.succ_le_succ (this l h)

theorem isPK_snoc {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)} {Γ : Cedent V}
    (h : IsPKDerivation d Φ ρ) (hs : PKStep Φ ρ Γ) (hd : ∀ φ ∈ Γ, depth φ ≤ d) :
    IsPKDerivation d Φ (ρ ++ [Γ]) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := h i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hi' : i = ρ.length := by
      simp at hi; omega
    subst hi'
    simp
    exact ⟨hs, hd⟩

theorem isPK_nil {V : Type} (d : ℕ) (Φ : Set (Cedent V)) : IsPKDerivation d Φ [] := by
  intro i hi; simp at hi

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

theorem isPK_weak_last {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)}
    {Γ Δ : Cedent V} (h : IsPKDerivation d Φ ρ) (hm : Γ ∈ ρ) (hs : Γ ⊆ Δ)
    (hd : ∀ φ ∈ Δ, depth φ ≤ d) :
    IsPKDerivationOf d Φ (ρ ++ [Δ]) Δ ∧ (ρ ++ [Δ]).length = ρ.length + 1 :=
  ⟨⟨isPK_snoc h (PKStep.weak Γ Δ hm hs) hd, by simp⟩, by simp⟩

theorem depth_or_pos {L W : ℕ} (ps : List (Fin L)) (b : Fin W) :
    depth (or (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) ≤ 1 := by
  have := depth_or_le (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W))) 0 (by
    intro φ hφ; simp at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
  simpa using this

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

theorem der_or {V : Type} {Φ : Set (Cedent V)} {Γ : Cedent V} (h0 : PKStep Φ [] Γ)
    (hΓ : ∀ φ ∈ Γ, depth φ ≤ 2) (φs : List (PKFormula V)) (X : Cedent V)
    (hs : Γ ⊆ X ++ φs) (hX : ∀ φ ∈ X, depth φ ≤ 2) (hφs : ∀ φ ∈ φs, depth φ ≤ 2)
    (hor : depth (or φs) ≤ 2) :
    ∃ ρ : List (Cedent V), IsPKDerivation 2 Φ ρ ∧ (or φs :: X) ∈ ρ ∧ ρ.length ≤ 3 := by
  have d1 : IsPKDerivation 2 Φ [Γ] := by
    have := isPK_snoc (isPK_nil 2 Φ) h0 hΓ
    simpa using this
  have d2 := isPK_snoc d1 (PKStep.weak Γ (X ++ φs) (by simp) hs) (by
    intro φ hφ; simp at hφ; rcases hφ with h | h
    · exact hX φ h
    · exact hφs φ h)
  have d3 := isPK_snoc d2 (PKStep.orI φs X (by simp)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | h
    · exact hor
    · exact hX φ h)
  exact ⟨_, d3, by simp, by simp⟩

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.E306

open PKFormula RefWPHP.Dev.Basic

theorem eq_3_6 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W k : ℕ) (hk : k + 1 < D) (b c : Fin W)
    (C C' Dc lC rC l' r' : Fin L) (j i : Fin n) (ℓ : Lit n),
    π.used ⟨k, by omega⟩ C = true → π.step ⟨k, by omega⟩ C = RStep.res j lC rC →
    π.used ⟨k, by omega⟩ C' = true → π.step ⟨k, by omega⟩ C' = RStep.res i l' r' →
    π.used ⟨k + 1, hk⟩ Dc = true → ℓ ∈ π.clause ⟨k + 1, hk⟩ Dc → ℓ ≠ (i, true) →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ
        [dual (Tpair C lC b c), neg (C', b), neg (Dc, c), Lsub π W ⟨k, by omega⟩ b ℓ] ∧
      ρ.length ≤ c₀ := by
  refine ⟨4, ?_⟩
  intro n m φ L D π W k hk b c C C' Dc lC rC l' r' j i ℓ hC hst hC' hst' hD hℓ hne
  have hdT : dual (Tpair C lC b c) = or [neg (C, b), neg (lC, c)] := by
    simp [Tpair, dual]
  have hdepT : depth (or [neg (C, b), neg (lC, c)] : PKFormula (Fin L × Fin W)) ≤ 2 := by
    have := depth_or_le [(neg (C, b) : PKFormula (Fin L × Fin W)), neg (lC, c)] 1 (by
      intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth])
    omega
  have hdepL : depth (Lsub π W ⟨k, by omega⟩ b ℓ) ≤ 2 := by
    have := depth_or_pos (((layerSlots π ⟨k, by omega⟩).filter
      fun C => decide (ℓ ∈ π.clause ⟨k, by omega⟩ C))) b
    unfold Lsub; omega
  have hlit : ∀ x : Fin L × Fin W, depth (neg x : PKFormula (Fin L × Fin W)) ≤ 2 := by
    intro x; simp [depth]
  have hall : ∀ φ' ∈ ([or [neg (C, b), neg (lC, c)], neg (C', b), neg (Dc, c),
      Lsub π W ⟨k, by omega⟩ b ℓ] : Cedent (Fin L × Fin W)), depth φ' ≤ 2 := by
    intro φ' hφ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ'
    rcases hφ' with rfl | rfl | rfl | rfl
    · exact hdepT
    · exact hlit _
    · exact hlit _
    · exact hdepL
  have hfin : ∀ ρ : List (Cedent (Fin L × Fin W)), IsPKDerivation 2 (phpCNF L W) ρ →
      ∀ Γ ∈ ρ, Γ ⊆ [or [neg (C, b), neg (lC, c)], neg (C', b), neg (Dc, c),
        Lsub π W ⟨k, by omega⟩ b ℓ] → ρ.length ≤ 3 →
      ∃ ρ' : List (Cedent (Fin L × Fin W)),
        IsPKDerivationOf 2 (phpCNF L W) ρ'
          [dual (Tpair C lC b c), neg (C', b), neg (Dc, c), Lsub π W ⟨k, by omega⟩ b ℓ] ∧
        ρ'.length ≤ 4 := by
    intro ρ hρ Γ hΓ hs hl
    rw [hdT]
    have := isPK_weak_last hρ hΓ hs hall
    exact ⟨_, this.1, by rw [this.2]; omega⟩
  by_cases hCC : C' = C
  · have hCC' : C = C' := hCC.symm
    subst hCC'
    rw [hst] at hst'
    simp only [RStep.res.injEq] at hst'
    obtain ⟨rfl, rfl, rfl⟩ := hst'
    by_cases hDl : Dc = lC
    · subst hDl
      obtain ⟨h1, hl1, hr1, hsub⟩ := π.res_ok ⟨k, by omega⟩ C j Dc rC hC hst
      have hℓ' : ℓ ∈ π.clause ⟨k, by omega⟩ C := by
        apply hsub
        simp only [Finset.mem_union, Finset.mem_erase]
        exact Or.inl ⟨hne, hℓ⟩
      let ps : List (PKFormula (Fin L × Fin W)) := (((layerSlots π ⟨k, by omega⟩).filter
        fun C => decide (ℓ ∈ π.clause ⟨k, by omega⟩ C))).map fun C => pos (C, b)
      have hmem : (pos (C, b) : PKFormula (Fin L × Fin W)) ∈ ps := by
        refine List.mem_map.2 ⟨C, ?_, rfl⟩
        simp [layerSlots, hC, hℓ']
      obtain ⟨ρ, hρ, hm, hl⟩ := der_or (Φ := phpCNF L W) (Γ := [pos (C, b), neg (C, b)])
        (PKStep.lem (C, b)) (by intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth])
        ps [neg (C, b)] (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl
                            · exact Or.inr hmem
                            · exact Or.inl rfl)
        (by intro φ hφ; simp at hφ; rw [hφ]; simp [depth])
        (by intro φ hφ; simp [ps] at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
        (by have := depth_or_pos (((layerSlots π ⟨k, by omega⟩).filter
              fun C => decide (ℓ ∈ π.clause ⟨k, by omega⟩ C))) b
            simpa [ps] using (by omega : _ ≤ 2))
      refine hfin ρ hρ _ hm ?_ hl
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · simp [Lsub, ps]
      · simp
    · have hax : [neg (Dc, c), neg (lC, c)] ∈ phpCNF L W := Or.inr ⟨Dc, lC, c, hDl, rfl⟩
      obtain ⟨ρ, hρ, hm, hl⟩ := der_or (Φ := phpCNF L W) (Γ := [neg (Dc, c), neg (lC, c)])
        (PKStep.hyp _ hax) (by intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth])
        [neg (C, b), neg (lC, c)] [neg (Dc, c)]
        (by intro x hx; simp at hx ⊢; tauto) (by intro φ hφ; simp at hφ; rw [hφ]; simp [depth])
        (by intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth]) hdepT
      refine hfin ρ hρ _ hm ?_ hl
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
  · have hax : [neg (C', b), neg (C, b)] ∈ phpCNF L W := Or.inr ⟨C', C, b, hCC, rfl⟩
    obtain ⟨ρ, hρ, hm, hl⟩ := der_or (Φ := phpCNF L W) (Γ := [neg (C', b), neg (C, b)])
      (PKStep.hyp _ hax) (by intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth])
      [neg (C, b), neg (lC, c)] [neg (C', b)]
      (by intro x hx; simp at hx ⊢; tauto) (by intro φ hφ; simp at hφ; rw [hφ]; simp [depth])
      (by intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth]) hdepT
    refine hfin ρ hρ _ hm ?_ hl
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp

end RefWPHP.Dev.E306
end

section
namespace RefWPHP

open PKFormula

theorem chk_eq_3_6 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W k : ℕ) (hk : k + 1 < D) (b c : Fin W)
    (C C' Dc lC rC l' r' : Fin L) (j i : Fin n) (ℓ : Lit n),
    π.used ⟨k, by omega⟩ C = true → π.step ⟨k, by omega⟩ C = RStep.res j lC rC →
    π.used ⟨k, by omega⟩ C' = true → π.step ⟨k, by omega⟩ C' = RStep.res i l' r' →
    π.used ⟨k + 1, hk⟩ Dc = true → ℓ ∈ π.clause ⟨k + 1, hk⟩ Dc → ℓ ≠ (i, true) →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ
        [dual (Tpair C lC b c), neg (C', b), neg (Dc, c), Lsub π W ⟨k, by omega⟩ b ℓ] ∧
      ρ.length ≤ c₀ := RefWPHP.Dev.E306.eq_3_6

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_eq_3_6 := @RefWPHP.chk_eq_3_6
