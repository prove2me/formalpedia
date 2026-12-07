-- Prove2me | solution 1 for LinSSWorst.theorem_3_2_privacy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:57:53.304519+00:00
-- url     : https://prove2.me/submissions/b9d8ac07-70ee-45a2-9e9f-aa65c0680c3e

import Mathlib
import Definitions.hex_7e.hex_58.Def_LinSSWorst_Realizes
import Definitions.hex_eb.hex_c3.Def_LinSSWorst_construction31

open LinSSWorst

theorem pmf_map_shift {α β : Type*} [Fintype α] [Nonempty α] [AddGroup α] (g h : α → β) (w : α)
    (hw : ∀ r, g (r + w) = h r) :
    (PMF.uniformOfFintype α).map g = (PMF.uniformOfFintype α).map h := by
  classical
  ext b
  simp only [PMF.map_apply]
  rw [← (Equiv.addRight w).tsum_eq]
  congr 1
  funext r
  simp only [Equiv.coe_addRight, PMF.uniformOfFintype_apply, hw]

namespace PrivProof

variable {F : Type*} [Field F] {n : ℕ}

/-- The pad `ω_{T*}` with `T* = B ∩ R`, which no party of the coalition `B` sees. -/
def Tstar (L : Finset (Fin n)) (x : Fin n → Bool) : PadIdx L :=
  ⟨Finset.univ.filter (fun j => j ∉ L ∧ x j = true), by
    intro j hj; simp only [Finset.mem_filter] at hj; simpa using hj.2.1⟩

def wp (L : Finset (Fin n)) (x : Fin n → Bool) (δ : F) : RandIdx L → F
  | Sum.inl T => if T = Tstar L x then -δ else 0
  | Sum.inr _ => 0

def w (f : (Fin n → Bool) → Bool) (L : Finset (Fin n)) (x : Fin n → Bool) (δ : F) :
    RandIdx L → F
  | Sum.inl T => wp L x δ (Sum.inl T)
  | Sum.inr p => if x p.1.2 = false ∧ ∀ k ∈ p.1.1, p.1.2 < k → x k = true then
      mask F f L p.1.1 δ (wp L x δ) else 0

theorem mask_w (f : (Fin n → Bool) → Bool) (L U : Finset (Fin n)) (x : Fin n → Bool) (δ : F) :
    mask F f L U δ (w f L x δ) = mask F f L U δ (wp L x δ) := rfl

theorem mask_wp_zero (f : (Fin n → Bool) → Bool) (hf : IsAccessStructure f)
    (L U : Finset (Fin n)) (x : Fin n → Bool) (hx : f x = false) (δ : F)
    (hU : ∀ j ∈ U, x j = true) : mask F f L U δ (wp L x δ) = 0 := by
  classical
  have hle : (fun j => decide (j ∈ U ∪ (Tstar L x).1)) ≤ x := by
    intro j
    by_cases hj : j ∈ U ∪ (Tstar L x).1
    · have : x j = true := by
        rcases Finset.mem_union.mp hj with h | h
        · exact hU j h
        · simp only [Tstar, Finset.mem_filter] at h; exact h.2.2
      simp [hj, this]
    · simp [hj]
  have hg : f (fun j => decide (j ∈ U ∪ (Tstar L x).1)) = false := by
    have := hf.1 hle; rw [hx] at this; exact le_bot_iff.mp this
  simp only [mask, wp, mul_ite, mul_neg, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, gamma, hg]
  ring

theorem view_zero (f : (Fin n → Bool) → Bool) (hf : IsAccessStructure f) (L : Finset (Fin n))
    (x : Fin n → Bool) (hx : f x = false) (δ : F) :
    view x (construction31 F f L (δ, w f L x δ)) = 0 := by
  classical
  funext ⟨i, hi⟩ k
  show shareVal F f L δ (w f L x δ) i k = 0
  rcases k with ⟨U, hUL, hiU⟩ | ⟨_ | ⟨T, hTL, hiT⟩, hiL⟩
  · simp only [shareVal, addShare]
    split_ifs with h
    · simp [w, hi]
    · rw [mask_w]
      by_cases hall : ∀ j ∈ U, x j = true
      · rw [mask_wp_zero f hf L U x hx δ hall, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter] at hp
        have : x p.1.2 = true := hall _ (hp.2 ▸ p.2.2.1)
        simp [w, this]
      · push Not at hall
        set S := U.filter (fun j => x j = false) with hS
        have hSne : S.Nonempty := by
          obtain ⟨j, hj, hxj⟩ := hall
          exact ⟨j, by simp [hS, hj, hxj]⟩
        set j₀ := S.max' hSne
        have hj₀S : j₀ ∈ S := S.max'_mem hSne
        simp only [hS, Finset.mem_filter] at hj₀S
        have hj₀i : j₀ < i := by
          rcases lt_trichotomy j₀ i with h' | h' | h'
          · exact h'
          · exact absurd (h' ▸ hj₀S.2) (by simp [hi])
          · exact absurd ⟨hUL, hiU, j₀, hj₀S.1, h'⟩ h
        have hmax : ∀ k ∈ U, j₀ < k → x k = true := by
          intro k hk hlt
          by_contra hxk
          have : k ∈ S := by simp [hS, hk, Bool.not_eq_true _ ▸ hxk]
          exact absurd (S.le_max' k this) (not_le.mpr hlt)
        have hp₀ : (U, j₀).1 ⊆ L ∧ (U, j₀).2 ∈ (U, j₀).1 ∧ ∃ k ∈ (U, j₀).1, (U, j₀).2 < k :=
          ⟨hUL, hj₀S.1, i, hiU, hj₀i⟩
        rw [Finset.sum_eq_single (⟨(U, j₀), hp₀⟩ : AddIdx L)]
        · simp only [w, hj₀S.2, true_and]
          rw [if_pos hmax, sub_self]
        · intro p hp hne
          simp only [Finset.mem_filter] at hp
          simp only [w]
          rw [if_neg]
          rintro ⟨hx1, hx2⟩
          apply hne
          obtain ⟨⟨U', j⟩, hp'⟩ := p
          simp only at hp hx1 hx2
          obtain ⟨-, rfl⟩ := hp
          have hj : j ∈ U' := hp'.2.1
          have : j = j₀ := by
            rcases lt_trichotomy j j₀ with h' | h' | h'
            · have := hx2 j₀ hj₀S.1 h'; simp [hj₀S.2] at this
            · exact h'
            · have := hmax j hj h'; simp [hx1] at this
          subst this; rfl
        · intro h'; exact absurd (by simp) h'
  · show mask F f L ∅ δ (w f L x δ) = 0
    rw [mask_w]
    exact mask_wp_zero f hf L ∅ x hx δ (by simp)
  · show w f L x δ (Sum.inl ⟨T, hTL⟩) = 0
    simp only [w, wp]
    rw [if_neg]
    intro hT
    apply hiT
    have : i ∈ (Tstar L x).1 := by simp [Tstar, hiL, hi]
    rw [← hT] at this
    exact this

end PrivProof

theorem solution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hf : LinSSWorst.IsAccessStructure f) (L : Finset (Fin n))
    (hL : L.Nonempty) (hR : Lᶜ.Nonempty) :
    LinSSWorst.Private f (LinSSWorst.construction31 F f L) := by
  classical
  intro x hx s s'
  symm
  apply pmf_map_shift _ _ (PrivProof.w f L x (s' - s))
  intro r
  have hsplit : ((s', r + PrivProof.w f L x (s' - s)) : F × (RandIdx L → F)) =
      (s, r) + (s' - s, PrivProof.w f L x (s' - s)) := by
    ext <;> simp
  rw [hsplit, map_add]
  have hz := PrivProof.view_zero f hf L x hx (s' - s)
  funext j k
  have := congrFun (congrFun hz j) k
  simp only [view, Pi.add_apply, Pi.zero_apply] at this ⊢
  rw [this, add_zero]
