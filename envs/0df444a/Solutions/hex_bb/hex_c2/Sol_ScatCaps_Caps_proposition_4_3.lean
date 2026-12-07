-- Prove2me | solution 1 for ScatCaps.Caps.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:24:35.538193+00:00
-- url     : https://prove2.me/submissions/4ceb7c38-02ab-4115-96e5-a687fa993533

import Mathlib
import Definitions.hex_63.hex_3e.Def_ScatCaps_Caps_Model
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

set_option autoImplicit false

namespace SCcap
open ScatCaps.Caps ScatCaps.LinearSets

variable {K : Type*} [Field K]

theorem collinear3 {r : ℕ} (a b c : Fin r → K) (hab : a ≠ b) :
    Collinear K ({a, b, c} : Set (Fin r → K)) ↔ ∃ l : K, c - a = l • (b - a) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    rw [vadd_eq_add] at hrb hrc
    have hrb0 : rb ≠ 0 := by
      intro h; apply hab; rw [hrb, h, zero_smul, zero_add]
    refine ⟨rc / rb, ?_⟩
    rw [hrb, hrc, add_sub_cancel_right, add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hrb0]
  · rintro ⟨l, hl⟩
    refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨l, by rw [vadd_eq_add, ← hl]; abel⟩

theorem cap_iff {r : ℕ} (S : AddSubgroup (Fin r → K)) :
    IsCap (S : Set (Fin r → K)) ↔
      ∀ d ∈ S, d ≠ 0 → ∀ l : K, l • d ∈ S → l = 0 ∨ l = 1 := by
  constructor
  · intro hcap d hd hd0 l hl
    by_contra hne
    push_neg at hne
    obtain ⟨hl0, hl1⟩ := hne
    apply hcap 0 S.zero_mem d hd (l • d) hl (Ne.symm hd0) (Ne.symm (smul_ne_zero hl0 hd0))
    · intro h
      apply hl1
      have : (l - 1) • d = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      rcases smul_eq_zero.1 this with h1 | h1
      · exact sub_eq_zero.1 h1
      · exact absurd h1 hd0
    · rw [collinear3 _ _ _ (Ne.symm hd0)]
      exact ⟨l, by simp⟩
  · intro h a ha b hb c hc hab hac hbc hcol
    rw [collinear3 _ _ _ hab] at hcol
    obtain ⟨l, hl⟩ := hcol
    have hd : b - a ∈ S := S.sub_mem hb ha
    have hd0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hld : l • (b - a) ∈ S := by rw [← hl]; exact S.sub_mem hc ha
    rcases h _ hd hd0 l hld with rfl | rfl
    · apply hac
      have : c - a = 0 := by rw [hl, zero_smul]
      exact (sub_eq_zero.1 this).symm
    · apply hbc
      have : c - a = b - a := by rw [hl, one_smul]
      exact (sub_left_inj.1 this).symm

theorem charTwo_of_card [Fintype K] {t : ℕ} (hK : Fintype.card K = 2 ^ t) (ht : 0 < t) :
    CharP K 2 := by
  have h0 := FiniteField.cast_card_eq_zero K
  rw [hK, Nat.cast_pow] at h0
  have h2 : ((2 : ℕ) : K) = 0 := by
    have := pow_eq_zero_iff (n := t) (by omega) |>.1 h0
    exact_mod_cast this
  have := CharP.ringChar_of_prime_eq_zero (R := K) Nat.prime_two h2
  rw [← this]
  exact ringChar.charP K

theorem mem_bot_iff [CharP K 2] (c : K) : c ∈ (⊥ : Subfield K) ↔ c = 0 ∨ c = 1 := by
  constructor
  · intro hc
    haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
    have h1 : c ∈ (frobenius K 2).eqLocusField (RingHom.id K) :=
      (show (⊥ : Subfield K) ≤ (frobenius K 2).eqLocusField (RingHom.id K) from bot_le) hc
    have h2 : frobenius K 2 c = RingHom.id K c := h1
    rw [frobenius_def, RingHom.id_apply] at h2
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h2, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · exact Subfield.zero_mem _
    · exact Subfield.one_mem _

/-- The additive subgroup carried by an `𝔽₂`-subspace. -/
def toAddSubgroup {r : ℕ} (U : Set (Fin r → K)) (hU : IsFqSubspace (⊥ : Subfield K) U) :
    AddSubgroup (Fin r → K) where
  carrier := U
  zero_mem' := hU.1
  add_mem' := fun {a b} ha hb => hU.2.1 a b ha hb
  neg_mem' := fun {a} ha => by
    have := hU.2.2 (-1) a ha
    simpa using this

theorem prop_4_3 [Fintype K] (t : ℕ) (hK : Fintype.card K = 2 ^ t) (ht : 1 < t) {r : ℕ}
    (U : Set (Fin r → K)) (hU : IsFqSubspace (⊥ : Subfield K) U) :
    IsScattered (⊥ : Subfield K) (⊤ : Subfield K) U ↔ IsTranslationCap U := by
  haveI := charTwo_of_card hK (by omega)
  have hcap := cap_iff (toAddSubgroup U hU)
  have hcoe : ((toAddSubgroup U hU : AddSubgroup (Fin r → K)) : Set (Fin r → K)) = U := rfl
  rw [hcoe] at hcap
  constructor
  · intro hsc
    refine ⟨hcap.2 ?_, toAddSubgroup U hU, rfl⟩
    intro d hd hd0 l hl
    exact (mem_bot_iff l).1 (hsc d hd hd0 ⟨l, Subfield.mem_top l⟩ hl)
  · rintro ⟨hc, -⟩ u hu hu0 c hcu
    exact (mem_bot_iff (c : K)).2 (hcap.1 hc u hu hu0 c hcu)

theorem lemma_4_5 [Fintype K] (t : ℕ) (hK : Fintype.card K = 2 ^ t) (ht : 1 < t) {r r' : ℕ}
    (G : AddSubgroup (Fin r → K)) (H : AddSubgroup (Fin r' → K))
    (hG : IsMaximalTranslationCap (KG G)) (hH : IsMaximalTranslationCap (KG H)) :
    IsMaximalTranslationCap (capProd (KG G) (KG H)) := by
  classical
  let e := Fin.appendEquiv (α := K) r r'
  let GH : AddSubgroup (Fin (r + r') → K) := (G.prod H).map
    ({ toFun := fun p => Fin.append p.1 p.2,
       map_zero' := by funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp,
       map_add' := fun p q => by
         funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp } :
      (Fin r → K) × (Fin r' → K) →+ (Fin (r + r') → K))
  have hGH : (GH : Set (Fin (r + r') → K)) = capProd (KG G) (KG H) := by
    ext x
    simp only [GH, AddSubgroup.coe_map, capProd, KG, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Set.mem_image, AddSubgroup.coe_prod, SetLike.mem_coe]
  have happ_inj : Function.Injective (fun p : (Fin r → K) × (Fin r' → K) => Fin.append p.1 p.2) :=
    e.injective
  refine ⟨⟨?_, GH, hGH⟩, ?_⟩
  · rw [← hGH, cap_iff]
    have hGc := (cap_iff G).1 hG.1.1
    have hHc := (cap_iff H).1 hH.1.1
    intro d hd hd0 l hl
    obtain ⟨⟨d1, d2⟩, ⟨hd1, hd2⟩, rfl⟩ := hd
    obtain ⟨⟨e1, e2⟩, ⟨he1, he2⟩, hee⟩ := hl
    have hsm : Fin.append e1 e2 = Fin.append (l • d1) (l • d2) := by
      have hee' : Fin.append e1 e2 = l • Fin.append d1 d2 := hee
      rw [hee']
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hpair := happ_inj (a₁ := (e1, e2)) (a₂ := (l • d1, l • d2)) hsm
    simp only [Prod.mk.injEq] at hpair
    by_cases h1 : d1 = 0
    · have h2 : d2 ≠ 0 := by
        intro h2; apply hd0
        show Fin.append d1 d2 = 0
        rw [h1, h2]; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      exact hHc d2 hd2 h2 l (by rw [← hpair.2]; exact he2)
    · exact hGc d1 hd1 h1 l (by rw [← hpair.1]; exact he1)
  · rw [← hGH]
    have hc1 := hG.2
    have hc2 := hH.2
    have : (GH : Set (Fin (r + r') → K)).ncard = (KG G).ncard * (KG H).ncard := by
      rw [hGH, capProd, Set.ncard_image_of_injective _ happ_inj, Set.ncard_prod]
    rw [this, mul_pow, hc1, hc2, ← pow_add]

end SCcap

open ScatCaps.Caps in
theorem solution (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) (ht : 1 < t) {r : ℕ} (U : Set (Fin r → K))
    (hU : ScatCaps.LinearSets.IsFqSubspace (⊥ : Subfield K) U) :
    ScatCaps.LinearSets.IsScattered (⊥ : Subfield K) (⊤ : Subfield K) U ↔ IsTranslationCap U :=
  SCcap.prop_4_3 t hK ht U hU

#print axioms solution
