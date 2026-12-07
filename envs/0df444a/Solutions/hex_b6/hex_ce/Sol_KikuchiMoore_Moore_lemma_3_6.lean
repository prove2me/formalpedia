-- Prove2me | solution 1 for KikuchiMoore.Moore.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:27:44.24336+00:00
-- url     : https://prove2.me/submissions/7ed6742e-1e40-4089-9f99-ea3d5cfdef47

import Definitions.hex_c9.hex_ec.Def_KikuchiMoore_Moore_Even

open scoped BigOperators

set_option autoImplicit false

namespace KM36
open KikuchiMoore.Moore

theorem hall_of_noCover {n : ℕ} (H : Hypergraph n) (L : ℕ)
    (hcover : ∀ Q, EvenCover H Q → L + 1 < Q.card)
    (W : Finset (Fin n)) (hW : W.card ≤ L) :
    ∃ rho : {F // F ∈ inducedEdges H W} → {v // v ∈ W},
      Function.Injective rho ∧ ∀ F, (rho F).val ∈ F.val := by
  classical
  set IE := inducedEdges H W with hIE
  have hsubW : ∀ F ∈ IE, F ⊆ W := fun F hF => (Finset.mem_filter.1 hF).2
  have hedge : ∀ F ∈ IE, F ∈ edges H := fun F hF => (Finset.mem_filter.1 hF).1
  have hall : ∀ S : Finset {F // F ∈ IE}, S.card ≤ (S.biUnion fun F => F.val).card := by
    intro S
    by_contra hlt
    push_neg at hlt
    set U := S.biUnion fun F => F.val with hU
    have hUW : U ⊆ W := by
      intro x hx
      obtain ⟨F, _, hxF⟩ := Finset.mem_biUnion.1 hx
      exact hsubW F.val F.2 hxF
    have hUcard : U.card ≤ L := (Finset.card_le_card hUW).trans hW
    let T := S.map (Function.Embedding.subtype _)
    have hTcard : T.card = S.card := Finset.card_map _
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (s := T) (n := U.card + 1)
      (by omega)
    have hT'sub : ∀ F ∈ T', F ⊆ U ∧ F ∈ edges H := by
      intro F hF
      obtain ⟨G, hG, rfl⟩ := Finset.mem_map.1 (hT'T hF)
      refine ⟨fun x hx => Finset.mem_biUnion.2 ⟨G, hG, hx⟩, hedge _ G.2⟩
    let v : ↥T' → (↥U → ZMod 2) := fun F x => if (x : Fin n) ∈ (F : Finset (Fin n)) then 1 else 0
    have hnli : ¬ LinearIndependent (ZMod 2) v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hT'card] at this
      omega
    obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
    let Q : Finset (Finset (Fin n)) :=
      (T'.attach.filter fun i => g i ≠ 0).map (Function.Embedding.subtype _)
    have hQcard : Q.card ≤ L + 1 := by
      have : Q.card ≤ T'.card := by
        rw [Finset.card_map]
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_attach])
      omega
    apply absurd (hcover Q ⟨?_, ?_, ?_⟩)
    · omega
    · exact ⟨i0.1, Finset.mem_map.2 ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hi0⟩, rfl⟩⟩
    · intro F hF
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hF
      exact (hT'sub i.1 i.2).2
    · intro x
      have hfilt : (Q.filter (x ∈ ·)).card =
          (T'.attach.filter fun i => g i ≠ 0 ∧ x ∈ (i : Finset (Fin n))).card := by
        simp only [Q, Finset.filter_map, Finset.card_map, Finset.filter_filter]
        rfl
      rw [hfilt]
      by_cases hxU : x ∈ U
      · have h1 := congrFun hg ⟨x, hxU⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
        have h2 : ∀ i : ↥T', g i * (if x ∈ (i : Finset (Fin n)) then (1 : ZMod 2) else 0) =
            if (g i ≠ 0 ∧ x ∈ (i : Finset (Fin n))) then 1 else 0 := by
          intro i
          have hg01 : g i = 0 ∨ g i = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (g i)
          rcases hg01 with h | h
          · simp [h]
          · simp [h]
        rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_boole] at h1
        rw [← ZMod.natCast_eq_zero_iff_even]
        rw [← Finset.attach_eq_univ] at h1
        exact h1
      · have : (T'.attach.filter fun i => g i ≠ 0 ∧ x ∈ (i : Finset (Fin n))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro i _ ⟨_, hx⟩
          exact hxU ((hT'sub i.1 i.2).1 hx)
        rw [this, Finset.card_empty]
        exact ⟨0, rfl⟩
  obtain ⟨f, hfinj, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨fun F => ⟨f F, hsubW F.1 F.2 (hfm F)⟩, ?_, fun F => hfm F⟩
  intro F G h
  exact hfinj (congrArg Subtype.val h)

theorem main {n l r : ℕ} (H : Hypergraph n)
    (hcover : ¬ HasCoverLE H (l + 2*r*evenLength n (2*r) l + 1)) :
    ∀ W : Finset (Fin n), W.card ≤ l + 2*r*evenLength n (2*r) l →
      ∃ rho : {F // F ∈ inducedEdges H W} → {v // v ∈ W},
        Function.Injective rho ∧ ∀ F, (rho F).val ∈ F.val := by
  intro W hW
  apply hall_of_noCover H (l + 2*r*evenLength n (2*r) l) _ W hW
  intro Q hQ
  by_contra hle
  push_neg at hle
  apply hcover
  refine ⟨Q, hQ, ?_⟩
  exact_mod_cast hle

end KM36

open KikuchiMoore.Moore in
theorem solution {n l r : ℕ} (H : Hypergraph n) (hr : 2 ≤ r)
    (hH : Uniform H (2*r)) (hc : Central n (2*r) l)
    (hcover : ¬ HasCoverLE H (l + 2*r*evenLength n (2*r) l + 1)) :
    ∀ W : Finset (Fin n), W.card ≤ l + 2*r*evenLength n (2*r) l →
      ∃ rho : {F // F ∈ inducedEdges H W} → {v // v ∈ W},
        Function.Injective rho ∧ ∀ F, (rho F).val ∈ F.val :=
  KM36.main H hcover

#print axioms solution
