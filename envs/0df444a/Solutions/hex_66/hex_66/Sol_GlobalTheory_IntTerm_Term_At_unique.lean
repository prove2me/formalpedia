-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.At.unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:55.657839+00:00
-- url     : https://prove2.me/submissions/2f162870-7e37-45af-895f-b17d68bf8640

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Theorems.hex_02.hex_9a.Thm_GlobalTheory_IntTerm_ptEntry_symm
import Theorems.hex_8b.hex_88.Thm_GlobalTheory_IntTerm_ptMat_row_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem ptEntry_inj : ∀ (bs cs : List (E × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → (∀ b ∈ cs, b.1 ≠ 0 ∧ 1 ≤ b.2) →
    (bs.map Prod.snd).sum = (cs.map Prod.snd).sum →
    (∀ a < (bs.map Prod.snd).sum, ∀ b < (bs.map Prod.snd).sum, ptEntry bs a b = ptEntry cs a b) → bs = cs
  | [], [], _, _, _, _ => rfl
  | [], (t, s) :: cs, _, h, e, _ => by
    have := (h (t, s) (by simp)).2
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at e this
    omega
  | (t, s) :: bs, [], h, _, e, _ => by
    have := (h (t, s) (by simp)).2
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at e this
    omega
  | (t, s) :: bs, (t', s') :: cs, h, h', e, k => by
    obtain ⟨ht, hs⟩ : t ≠ 0 ∧ 1 ≤ s := h (t, s) (by simp)
    obtain ⟨-, hs'⟩ : t' ≠ 0 ∧ 1 ≤ s' := h' (t', s') (by simp)
    simp only [List.map_cons, List.sum_cons] at e k
    have k0 := k 0 (by omega) (s - 1) (by omega)
    rw [ptEntry, if_pos (by omega), if_pos (by omega), ptEntry] at k0
    have hss : s = s' ∧ t = t' := by
      split_ifs at k0
      · exact ⟨by omega, k0⟩
      · exact absurd k0 ht
      · omega
      · exact absurd k0 ht
    obtain ⟨rfl, rfl⟩ := hss
    congr 1
    refine ptEntry_inj bs cs (fun b hb => h b (by simp [hb])) (fun b hb => h' b (by simp [hb])) (by omega)
      fun a ha b hb => ?_
    have := k (a + s) (by omega) (b + s) (by omega)
    rwa [ptEntry, ptEntry, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel] at this
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem ptMat_injective {m : ℕ} : Function.Injective (ptMat : Point E m → Matrix (Fin m) (Fin m) E) := by
  intro w w' h
  refine Subtype.ext (ptEntry_inj _ _ w.2.1 w'.2.1 (w.2.2.trans w'.2.2.symm) fun a ha b hb => ?_)
  rw [w.2.2] at ha hb
  exact congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem ptEntry_row : ∀ (bs : List (E × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) →
    ∀ a < (bs.map Prod.snd).sum, ∃ c < (bs.map Prod.snd).sum,
      ptEntry bs a c ≠ 0 ∧ ∀ b, b ≠ c → ptEntry bs a b = 0
  | [], _, a, ha => by simp at ha
  | (t, s) :: bs, h, a, ha => by
    have ht : t ≠ 0 := (h (t, s) (by simp)).1
    simp only [List.map_cons, List.sum_cons] at ha ⊢
    by_cases has : a < s
    · refine ⟨s - 1 - a, by omega, ?_, fun b hb => ?_⟩
      · rw [ptEntry, if_pos (by omega), if_pos (by omega)]; exact ht
      · rw [ptEntry]
        split_ifs <;> first | rfl | omega
    · obtain ⟨c, hc, h1, h2⟩ := ptEntry_row bs (fun b hb => h b (by simp [hb])) (a - s) (by omega)
      refine ⟨c + s, by omega, ?_, fun b hb => ?_⟩
      · rw [ptEntry, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]; exact h1
      · rw [ptEntry, if_neg (by omega)]
        split_ifs
        · exact h2 _ (by omega)
        · rfl
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem ptMat_monomial {m : ℕ} (w : Point E m) (a : Fin m) :
    ∃ c, ptMat w a c ≠ 0 ∧ (∀ b, b ≠ c → ptMat w a b = 0) ∧ ∀ k, k ≠ a → ptMat w k c = 0 := by
  have row (a : Fin m) : ∃ c, ptMat w a c ≠ 0 ∧ ∀ b, b ≠ c → ptMat w a b = 0 := by
    obtain ⟨c, hc, h1, h2⟩ := ptEntry_row w.1 w.2.1 a (by rw [w.2.2]; exact a.2)
    rw [w.2.2] at hc
    exact ⟨⟨c, hc⟩, h1, fun b hb => h2 b fun e => hb (Fin.ext e)⟩
  have sy (a b : Fin m) : ptMat w a b = ptMat w b a := ptEntry_symm _ _ _
  obtain ⟨c, h1, h2⟩ := row a
  obtain ⟨d, -, h4⟩ := row c
  obtain rfl : a = d := by_contra fun e => h1 ((sy a c).trans (h4 a e))
  exact ⟨c, h1, h2, fun k hk => (sy k c).trans (h4 k hk)⟩
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem liesAt_unique {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (w w' : Point E (r + 1))
    (h : LiesAt w Z) (h' : LiesAt w' Z) : w = w' := by
  obtain ⟨l, u, hl, hu, e⟩ := h
  obtain ⟨l', u', hl', hu', e'⟩ := h'
  refine ptMat_injective (Matrix.ext fun a b => ?_)
  obtain ⟨c, h1, h2, h3⟩ := ptMat_monomial w a
  obtain ⟨c', k1, k2, k3⟩ := ptMat_monomial w' a
  have p := ptMat_row_le hl hu hl' hu' (e.symm.trans e') h1 h3 k2
  have q := ptMat_row_le hl' hu' hl hu (e'.symm.trans e) k1 k3 h2
  obtain rfl : c' = c := le_antisymm p.1 q.1
  rcases eq_or_ne b c' with rfl | hb
  · exact p.2 rfl
  · rw [h2 b hb, k2 b hb]
end GlobalTheory.IntTerm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E} {T' : E}
  {P : Matrix (Fin n) (Fin (r + 1)) E}
theorem solution {t : Term σ J T' g P} {w w' : Point E (r + 1)} (h : t.At w) (h' : t.At w') : w = w' := by
  exact liesAt_unique t.Zhat _ _ h h'
