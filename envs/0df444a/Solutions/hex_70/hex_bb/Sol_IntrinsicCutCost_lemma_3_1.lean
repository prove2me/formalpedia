-- Prove2me | solution 1 for IntrinsicCutCost.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:28:27.259154+00:00
-- url     : https://prove2.me/submissions/26ea2ffe-de34-43f5-891a-248ce5114708

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open IntrinsicCutCost
open Matrix

namespace ICCLemma31

variable {D : Type} [Fintype D] [DecidableEq D]

lemma mem_supp_iff (S : Submodule (ZMod 2) (BinVec D)) (T : Set D) (v : BinVec D) :
    v ∈ supportedIn S T ↔ v ∈ S ∧ ∀ q, q ∉ T → ∀ i, v (q, i) = 0 := by
  unfold supportedIn; rw [Submodule.mem_inf]; rfl

lemma supp_le (S : Submodule (ZMod 2) (BinVec D)) (T : Set D) : supportedIn S T ≤ S :=
  inf_le_left

lemma notin_bsupp {v : BinVec D} {q : D} (h : q ∉ bsupp v) : ∀ i, v (q, i) = 0 := by
  simp only [bsupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

lemma noncross_mem (S : Submodule (ZMod 2) (BinVec D)) (U : Set D) (v : BinVec D) (hv : v ∈ S)
    (hc : ¬ Crosses U v) : v ∈ supportedIn S U ⊔ supportedIn S Uᶜ := by
  unfold Crosses at hc
  rw [not_and_or] at hc
  rcases hc with h | h
  · apply Submodule.mem_sup_right
    rw [mem_supp_iff]
    refine ⟨hv, fun q hq => ?_⟩
    have hqU : q ∈ U := by simpa using hq
    exact notin_bsupp (fun hb => h ⟨q, hb, hqU⟩)
  · apply Submodule.mem_sup_left
    rw [mem_supp_iff]
    refine ⟨hv, fun q hq => ?_⟩
    exact notin_bsupp (fun hb => h ⟨q, hb, hq⟩)

lemma not_cross_of_supp {S : Submodule (ZMod 2) (BinVec D)} {T : Set D} {v : BinVec D}
    (hv : v ∈ supportedIn S T) (U : Set D) (hTU : T = U ∨ T = Uᶜ) : ¬ Crosses U v := by
  rw [mem_supp_iff] at hv
  rintro ⟨⟨q, hq, hqU⟩, ⟨q', hq', hq'U⟩⟩
  rcases hTU with rfl | rfl
  · have := hv.2 q' hq'U
    simp only [bsupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    rcases hq' with h0 | h1
    · exact h0 (this 0)
    · exact h1 (this 1)
  · have := hv.2 q (by simpa using hqU)
    simp only [bsupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with h0 | h1
    · exact h0 (this 0)
    · exact h1 (this 1)

lemma supp_inf_eq_bot (S : Submodule (ZMod 2) (BinVec D)) (T : Set D) :
    supportedIn S T ⊓ supportedIn S Tᶜ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  rw [Submodule.mem_inf, mem_supp_iff, mem_supp_iff] at hv
  obtain ⟨⟨_, hv1⟩, ⟨_, hv2⟩⟩ := hv
  funext ⟨q, i⟩
  by_cases hq : q ∈ T
  · exact hv2 q (by simpa using hq) i
  · exact hv1 q hq i

lemma finrank_T (S : Submodule (ZMod 2) (BinVec D)) (T : Set D) :
    Module.finrank (ZMod 2) ↥(supportedIn S T ⊔ supportedIn S Tᶜ) =
      Module.finrank (ZMod 2) ↥(supportedIn S T) + Module.finrank (ZMod 2) ↥(supportedIn S Tᶜ) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn S T) (supportedIn S Tᶜ)
  rw [supp_inf_eq_bot, finrank_bot] at h1
  omega

lemma coe_basis_li {W : Submodule (ZMod 2) (BinVec D)} {n : ℕ}
    (bW : Module.Basis (Fin n) (ZMod 2) W) :
    LinearIndependent (ZMod 2) (fun i => (bW i : BinVec D)) :=
  bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)

lemma coe_basis_span {W : Submodule (ZMod 2) (BinVec D)} {n : ℕ}
    (bW : Module.Basis (Fin n) (ZMod 2) W) :
    Submodule.span (ZMod 2) (Set.range (fun i => (bW i : BinVec D))) = W := by
  have h : Set.range (fun i => (bW i : BinVec D)) = W.subtype '' Set.range bW := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, bW.span_eq, Submodule.map_subtype_top]

end ICCLemma31

open ICCLemma31

open Classical in
/-- Lemma 3.1 (arXiv:2609.39705v2, p. 14): `χ_U(S)` is the minimum number of crossing generators
over all generating sets of `S`, and the minimum is attained by a basis. -/
theorem solution {D : Type} [Fintype D] [DecidableEq D]
    (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) :
    (∀ (ι : Type) [Fintype ι] (g : ι → BinVec D),
        Submodule.span (ZMod 2) (Set.range g) = S →
        chi S (U : Set D) ≤ (Finset.univ.filter fun i => Crosses (U : Set D) (g i)).card) ∧
    ∃ b : Fin (Module.finrank (ZMod 2) S) → BinVec D,
      LinearIndependent (ZMod 2) b ∧ Submodule.span (ZMod 2) (Set.range b) = S ∧
      (Finset.univ.filter fun i => Crosses (U : Set D) (b i)).card = chi S (U : Set D) := by
  have hT := finrank_T S (U : Set D)
  refine ⟨?_, ?_⟩
  · intro ι _ g hg
    have hle : S ≤ (supportedIn S (U : Set D) ⊔ supportedIn S (U : Set D)ᶜ) ⊔
        Submodule.span (ZMod 2)
          (((Finset.univ.filter fun i => Crosses (U : Set D) (g i)).image g : Finset (BinVec D)) :
            Set (BinVec D)) := by
      refine hg.symm.le.trans ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hci : Crosses (U : Set D) (g i)
      · apply Submodule.mem_sup_right
        apply Submodule.subset_span
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
          Set.mem_ofPred_eq]
        exact ⟨i, hci, rfl⟩
      · apply Submodule.mem_sup_left
        exact noncross_mem S (U : Set D) (g i) (hg ▸ Submodule.subset_span ⟨i, rfl⟩) hci
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (supportedIn S (U : Set D) ⊔ supportedIn S (U : Set D)ᶜ)
      (Submodule.span (ZMod 2)
          (((Finset.univ.filter fun i => Crosses (U : Set D) (g i)).image g : Finset (BinVec D)) :
            Set (BinVec D)))
    have h3 := finrank_span_finset_le_card (R := ZMod 2)
      ((Finset.univ.filter fun i => Crosses (U : Set D) (g i)).image g)
    have h4 := Finset.card_image_le (s := Finset.univ.filter fun i => Crosses (U : Set D) (g i))
      (f := g)
    unfold Set.finrank at h3
    unfold chi
    omega
  · set SU := supportedIn S (U : Set D) with hSU
    set SUc := supportedIn S (U : Set D)ᶜ with hSUc
    have hTS : SU ⊔ SUc ≤ S := sup_le (supp_le S _) (supp_le S _)
    obtain ⟨W₀, hW₀⟩ := exists_isCompl (SU ⊔ SUc)
    set W := W₀ ⊓ S with hWdef
    have hWS : W ≤ S := inf_le_right
    have hTW : (SU ⊔ SUc) ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      calc (SU ⊔ SUc) ⊓ W ≤ (SU ⊔ SUc) ⊓ W₀ := inf_le_inf_left _ inf_le_left
        _ = ⊥ := hW₀.inf_eq_bot
    have hTWS : (SU ⊔ SUc) ⊔ W = S := by
      rw [hWdef, ← sup_inf_assoc_of_le W₀ hTS, hW₀.sup_eq_top, top_inf_eq]
    have hdimS : Module.finrank (ZMod 2) S =
        Module.finrank (ZMod 2) ↥(SU ⊔ SUc) + Module.finrank (ZMod 2) W := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (SU ⊔ SUc) W
      rw [hTW, finrank_bot, hTWS] at this
      omega
    have hdimW : Module.finrank (ZMod 2) W = chi S (U : Set D) := by
      unfold chi; rw [← hSU, ← hSUc]; omega
    let bU := Module.finBasis (ZMod 2) SU
    let bUc := Module.finBasis (ZMod 2) SUc
    let bW := Module.finBasis (ZMod 2) W
    let vU : Fin (Module.finrank (ZMod 2) SU) → BinVec D := fun i => (bU i : BinVec D)
    let vUc : Fin (Module.finrank (ZMod 2) SUc) → BinVec D := fun i => (bUc i : BinVec D)
    let vW : Fin (Module.finrank (ZMod 2) W) → BinVec D := fun i => (bW i : BinVec D)
    let v := Sum.elim (Sum.elim vU vUc) vW
    have hspanU : Submodule.span (ZMod 2) (Set.range vU) = SU := coe_basis_span bU
    have hspanUc : Submodule.span (ZMod 2) (Set.range vUc) = SUc := coe_basis_span bUc
    have hspanW : Submodule.span (ZMod 2) (Set.range vW) = W := coe_basis_span bW
    have hspan12 : Submodule.span (ZMod 2) (Set.range (Sum.elim vU vUc)) = SU ⊔ SUc := by
      rw [Set.Sum.elim_range, Submodule.span_union, hspanU, hspanUc]
    have hli12 : LinearIndependent (ZMod 2) (Sum.elim vU vUc) :=
      (coe_basis_li bU).sum_type (coe_basis_li bUc)
        (by rw [hspanU, hspanUc, disjoint_iff]; exact supp_inf_eq_bot S _)
    have hli : LinearIndependent (ZMod 2) v :=
      hli12.sum_type (coe_basis_li bW) (by rw [hspan12, hspanW, disjoint_iff]; exact hTW)
    have hspan : Submodule.span (ZMod 2) (Set.range v) = S := by
      rw [Set.Sum.elim_range, Submodule.span_union, hspan12, hspanW, hTWS]
    have hdim : Module.finrank (ZMod 2) SU + Module.finrank (ZMod 2) SUc +
        Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S := by omega
    let e : (Fin (Module.finrank (ZMod 2) SU) ⊕ Fin (Module.finrank (ZMod 2) SUc)) ⊕
        Fin (Module.finrank (ZMod 2) W) ≃ Fin (Module.finrank (ZMod 2) S) :=
      ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr hdim)
    have hU0 : ∀ i, ¬ Crosses (U : Set D) (vU i) :=
      fun i => not_cross_of_supp (bU i).2 _ (Or.inl rfl)
    have hUc0 : ∀ i, ¬ Crosses (U : Set D) (vUc i) :=
      fun i => not_cross_of_supp (bUc i).2 _ (Or.inr rfl)
    have hW1 : ∀ i, Crosses (U : Set D) (vW i) := by
      intro i
      by_contra hc
      have h1 : vW i ∈ SU ⊔ SUc := noncross_mem S _ (vW i) (hWS (bW i).2) hc
      have h2 : vW i ∈ W := (bW i).2
      have h3 : vW i ∈ (SU ⊔ SUc) ⊓ W := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rw [hTW, Submodule.mem_bot] at h3
      exact bW.ne_zero i (Subtype.ext h3)
    refine ⟨v ∘ e.symm, ?_, ?_, ?_⟩
    · exact (linearIndependent_equiv e.symm).mpr hli
    · rw [e.symm.surjective.range_comp]; exact hspan
    · rw [Finset.card_filter]
      rw [show (∑ i, if Crosses (U : Set D) ((v ∘ e.symm) i) then 1 else 0) =
          ∑ j, if Crosses (U : Set D) (v j) then 1 else 0 from
        Equiv.sum_comp e.symm (fun j => if Crosses (U : Set D) (v j) then 1 else 0)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [v, Sum.elim_inl, Sum.elim_inr, hU0, hUc0, hW1, if_false, if_true,
        Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      exact hdimW
