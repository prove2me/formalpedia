-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expander_contraction_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:50:08.861239+00:00
-- url     : https://prove2.me/submissions/2e84eff1-63a2-4ac5-91f2-45da6266dfdc

import Definitions.hex_8f.hex_32.Def_AdaptiveRefresh_Main_Reduction_ContractionEnergy

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

section

open Matrix WeightedSpectralSketch.LowerBound

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem spectralApprox_iff_energy {n : ℕ} {ε : ℝ} {G H : Graph}
    (hG : ValidGraph n G) :
    SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
      (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
      weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x := by
  unfold SpectralApprox WeightedSpectralSketch.LowerBound.IsSpectralApprox
  have hs : (lapMat (pairWeights n H)).IsSymm := lapMat_isSymm _ (pairWeights_symm n H)
  simp only [hs, true_and, laplacian, laplacianForm, pairWeight_slotWeights_eq n G hG,
    dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H), weightedEnergy]

end

private theorem weightedEnergy_append (n : ℕ) (G H : Graph) (x : Fin n → ℝ) :
    weightedEnergy n (G ++ H) x = weightedEnergy n G x + weightedEnergy n H x := by
  simp only [weightedEnergy, lapForm, pairWeights, List.map_append, List.sum_append,
    add_mul, Finset.sum_add_distrib, mul_add]

private theorem weightedEnergy_nil (n : ℕ) (x : Fin n → ℝ) :
    weightedEnergy n [] x = 0 := by
  simp [weightedEnergy, lapForm, pairWeights]

private theorem weightedEnergy_perm (n : ℕ) {G H : Graph} (h : G.Perm H) (x : Fin n → ℝ) :
    weightedEnergy n G x = weightedEnergy n H x := by
  have he : pairWeights n G = pairWeights n H := by
    funext u v
    unfold pairWeights
    exact (h.map _).sum_eq
  simp only [weightedEnergy, he]

theorem sparsifierSpec_of_perm {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal) :
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length := by
  refine ⟨⟨(hPerm.map Edge.id).nodup_iff.mpr hSub.1,
    fun e he => hSub.2 e (hPerm.mem_iff.mp he)⟩, ?_, hPerm.length_eq⟩
  apply (spectralApprox_iff_energy hG).mpr
  intro x
  rw [weightedEnergy_perm n hPerm x]
  exact (spectralApprox_iff_energy hG).mp hSpec x

private theorem subgraph_mem_ids {n : ℕ} {G H : Graph} (h : ReweightedSubgraph n G H)
    {i : ℕ} (hi : i ∈ H.map Edge.id) : i ∈ G.map Edge.id := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  obtain ⟨_, _, _, _, f, hf, hid, _⟩ := h.2 e he
  exact List.mem_map.mpr ⟨f, hf, hid.symm⟩

private theorem reweighted_append {n : ℕ} {G₁ G₂ H₁ H₂ : Graph}
    (hN : ((G₁ ++ G₂).map Edge.id).Nodup)
    (h₁ : ReweightedSubgraph n G₁ H₁) (h₂ : ReweightedSubgraph n G₂ H₂) :
    ReweightedSubgraph n (G₁ ++ G₂) (H₁ ++ H₂) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append] at hN ⊢
    refine List.Nodup.append h₁.1 h₂.1 ?_
    intro i hi hj
    exact hN.disjoint (subgraph_mem_ids h₁ hi) (subgraph_mem_ids h₂ hj)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hu, hv, hne, hw, f, hf, hid, hend⟩ := h₁.2 e he
      exact ⟨hu, hv, hne, hw, f, List.mem_append_left _ hf, hid, hend⟩
    · obtain ⟨hu, hv, hne, hw, f, hf, hid, hend⟩ := h₂.2 e he
      exact ⟨hu, hv, hne, hw, f, List.mem_append_right _ hf, hid, hend⟩

private noncomputable def valueAt {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

private theorem energy_singleton {n : ℕ} (x : Fin n → ℝ) (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    weightedEnergy n [e] x = e.weight * (valueAt x e.u - valueAt x e.v) ^ 2 := by
  let u : Fin n := ⟨e.u, hu⟩
  let v : Fin n := ⟨e.v, hv⟩
  have hn : u ≠ v := fun h => hne (congrArg Fin.val h)
  have hcoeff (i j : Fin n) : pairWeights n [e] i j =
      (if i = u then if j = v then e.weight else 0 else 0) +
      (if i = v then if j = u then e.weight else 0 else 0) := by
    simp only [pairWeights, List.map_singleton, List.sum_singleton]
    have hu' (a : Fin n) : e.u = a.val ↔ a = u := by
      constructor
      · exact fun h => Fin.ext h.symm
      · rintro rfl
        rfl
    have hv' (a : Fin n) : e.v = a.val ↔ a = v := by
      constructor
      · exact fun h => Fin.ext h.symm
      · rintro rfl
        rfl
    simp only [hu', hv']
    by_cases hi : i = u
    · subst i
      simp [hn]
    · simp [hi, apply_ite]
      split <;> simp_all
  have hsum (a b : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, if i = a then if j = b
        then e.weight * (x i - x j) ^ 2 else 0 else 0) =
        e.weight * (x a - x b) ^ 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [weightedEnergy, lapForm, hcoeff, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, hsum]
  simp only [valueAt, dif_pos hu, dif_pos hv]
  change (1 / 2 : ℝ) * (e.weight * (x u - x v) ^ 2 +
    e.weight * (x v - x u) ^ 2) = e.weight * (x u - x v) ^ 2
  ring

private def parentLabel {n : ℕ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) (i : Fin p.parent.length) : Fin n :=
  ⟨p.parent[i.val], hp _ (List.getElem_mem _)⟩

private theorem weightedEnergy_cons {n : ℕ} (e : Edge) (H : Graph) (x : Fin n → ℝ) :
    weightedEnergy n (e :: H) x = weightedEnergy n [e] x + weightedEnergy n H x :=
  weightedEnergy_append n [e] H x

private theorem contractPiece_cons_of_bounds (p : ExpanderPiece) (e : Edge) (H : Graph)
    (hu : e.u < p.parent.length) (hv : e.v < p.parent.length) :
    contractPiece p (e :: H) =
      if p.parent[e.u] = p.parent[e.v] then contractPiece p H
      else {e with u := p.parent[e.u], v := p.parent[e.v]} :: contractPiece p H := by
  simp only [contractPiece, List.filterMap_cons, List.getElem?_eq_getElem hu,
    List.getElem?_eq_getElem hv]
  split <;> simp_all

private theorem energy_contractPiece {n : ℕ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {H : Graph}
    (hH : ∀ e ∈ H, e.u < p.parent.length ∧ e.v < p.parent.length ∧ e.u ≠ e.v)
    (x : Fin n → ℝ) :
    weightedEnergy n (contractPiece p H) x =
      weightedEnergy p.parent.length H (x ∘ parentLabel p hp) := by
  induction H with
  | nil => simp [contractPiece, weightedEnergy_nil]
  | cons e H ih =>
    obtain ⟨hu, hv, hne⟩ := hH e (by simp)
    have htail := ih (fun f hf => hH f (List.mem_cons_of_mem e hf))
    have hparentU := hp _ (List.getElem_mem hu)
    have hparentV := hp _ (List.getElem_mem hv)
    rw [contractPiece_cons_of_bounds p e H hu hv]
    rw [weightedEnergy_cons, energy_singleton _ e hu hv hne, ← htail]
    simp only [valueAt, dif_pos hu, dif_pos hv, Function.comp_apply, parentLabel]
    by_cases hloop : p.parent[e.u] = p.parent[e.v]
    · rw [if_pos hloop]
      have hlabels : (⟨p.parent[e.u], hparentU⟩ : Fin n) =
          ⟨p.parent[e.v], hparentV⟩ := Fin.ext hloop
      rw [hlabels]
      simp
    · rw [if_neg hloop]
      rw [weightedEnergy_cons, energy_singleton x
        {e with u := p.parent[e.u], v := p.parent[e.v]} hparentU hparentV hloop]
      simp only [valueAt, dif_pos hparentU, dif_pos hparentV]

private theorem contractPiece_mem {p : ExpanderPiece} {H : Graph} {g : Edge}
    (hg : g ∈ contractPiece p H) :
    ∃ e ∈ H, ∃ (hu : e.u < p.parent.length) (hv : e.v < p.parent.length),
      p.parent[e.u] ≠ p.parent[e.v] ∧
      g = {e with u := p.parent[e.u], v := p.parent[e.v]} := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp hg
  change (p.parent[e.u]?.bind fun u => p.parent[e.v]?.bind fun v =>
    if u = v then none else some {e with u := u, v := v}) = some g at h
  by_cases hu : e.u < p.parent.length
  · by_cases hv : e.v < p.parent.length
    · simp only [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
        Option.bind_some] at h
      split at h
      · contradiction
      · exact ⟨e, he, hu, hv, ‹_ ≠ _›, (Option.some.inj h).symm⟩
    · simp [List.getElem?_eq_getElem hu, List.getElem?_eq_none (Nat.le_of_not_lt hv)] at h
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hu)] at h

private theorem contractPiece_ids_sublist (p : ExpanderPiece) (H : Graph)
    (hb : ∀ e ∈ H, e.u < p.parent.length ∧ e.v < p.parent.length) :
    ((contractPiece p H).map Edge.id).Sublist (H.map Edge.id) := by
  induction H with
  | nil => simp [contractPiece]
  | cons e H ih =>
    obtain ⟨hu, hv⟩ := hb e (by simp)
    have htail := ih (fun f hf => hb f (List.mem_cons_of_mem e hf))
    rw [contractPiece_cons_of_bounds p e H hu hv]
    split
    · exact htail.cons _
    · exact htail.cons_cons _

private theorem contractPiece_reweighted {n : ℕ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {G H : Graph}
    (hSub : ReweightedSubgraph p.parent.length G H) :
    ReweightedSubgraph n (contractPiece p G) (contractPiece p H) := by
  refine ⟨(contractPiece_ids_sublist p H (fun e he => ⟨(hSub.2 e he).1,
    (hSub.2 e he).2.1⟩)).nodup hSub.1, ?_⟩
  intro g hg
  obtain ⟨e, he, hu, hv, hne, rfl⟩ := contractPiece_mem hg
  obtain ⟨_, _, _, hw, f, hf, hid, hends⟩ := hSub.2 e he
  refine ⟨hp _ (List.getElem_mem hu), hp _ (List.getElem_mem hv), hne, hw, ?_⟩
  rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hfu : f.u < p.parent.length := h₁ ▸ hu
    have hfv : f.v < p.parent.length := h₂ ▸ hv
    have hpu : p.parent[e.u] = p.parent[f.u] := by simp only [h₁]
    have hpv : p.parent[e.v] = p.parent[f.v] := by simp only [h₂]
    refine ⟨{f with u := p.parent[f.u], v := p.parent[f.v]}, ?_, hid, Or.inl ⟨hpu, hpv⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨f, hf, ?_⟩
    simpa [List.getElem?_eq_getElem hfu, List.getElem?_eq_getElem hfv, ← hpu, ← hpv]
      using hne
  · have hfu : f.u < p.parent.length := h₂ ▸ hv
    have hfv : f.v < p.parent.length := h₁ ▸ hu
    have hpu : p.parent[e.u] = p.parent[f.v] := by simp only [h₁]
    have hpv : p.parent[e.v] = p.parent[f.u] := by simp only [h₂]
    refine ⟨{f with u := p.parent[f.u], v := p.parent[f.v]}, ?_, hid, Or.inr ⟨hpu, hpv⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨f, hf, ?_⟩
    simpa [List.getElem?_eq_getElem hfu, List.getElem?_eq_getElem hfv, ← hpu, ← hpv]
      using hne.symm

theorem contractPiece_sparsifier {n : ℕ} {ε : ℝ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {G H : Graph}
    (hG : ValidGraph p.parent.length G) (hContract : ValidGraph n (contractPiece p G))
    (hSub : ReweightedSubgraph p.parent.length G H)
    (hSpec : SpectralApprox p.parent.length ε G H) :
    ReweightedSubgraph n (contractPiece p G) (contractPiece p H) ∧
      SpectralApprox n ε (contractPiece p G) (contractPiece p H) := by
  refine ⟨contractPiece_reweighted p hp hSub, (spectralApprox_iff_energy hContract).mpr ?_⟩
  intro x
  rw [energy_contractPiece p hp (fun e he => ⟨(hG.2 e he).1, (hG.2 e he).2.1,
    (hG.2 e he).2.2.1⟩), energy_contractPiece p hp (fun e he => ⟨(hSub.2 e he).1,
      (hSub.2 e he).2.1, (hSub.2 e he).2.2.1⟩)]
  exact (spectralApprox_iff_energy hG).mp hSpec (x ∘ parentLabel p hp)

theorem combine_expander_sparsifiers {n : ℕ} {ε : ℝ} {G : Graph}
    (hG : ValidGraph n G) (pieces : List (ExpanderPiece × Graph))
    (hpartition : (pieces.flatMap fun item => contractPiece item.1 item.1.live).Perm G)
    (hPieces : ∀ item ∈ pieces,
      (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
      ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
      SpectralApprox item.1.parent.length ε item.1.live item.2) :
    ReweightedSubgraph n G (pieces.flatMap fun item => contractPiece item.1 item.2) ∧
      SpectralApprox n ε G (pieces.flatMap fun item => contractPiece item.1 item.2) := by
  let input (xs : List (ExpanderPiece × Graph)) :=
    xs.flatMap fun item => contractPiece item.1 item.1.live
  let output (xs : List (ExpanderPiece × Graph)) :=
    xs.flatMap fun item => contractPiece item.1 item.2
  have combine (xs : List (ExpanderPiece × Graph)) (hValid : ValidGraph n (input xs))
      (hEach : ∀ item ∈ xs,
        (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
        ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
        SpectralApprox item.1.parent.length ε item.1.live item.2) :
      ReweightedSubgraph n (input xs) (output xs) ∧
      ∀ x, (1 - ε) * weightedEnergy n (input xs) x ≤ weightedEnergy n (output xs) x ∧
        weightedEnergy n (output xs) x ≤ (1 + ε) * weightedEnergy n (input xs) x := by
    induction xs with
    | nil => simp [input, output, ReweightedSubgraph, weightedEnergy_nil]
    | cons item xs ih =>
      simp only [input, output, List.flatMap_cons] at hValid ⊢
      have hN := hValid.1
      rw [List.map_append] at hN
      have hHead : ValidGraph n (contractPiece item.1 item.1.live) :=
        ⟨hN.of_append_left, fun e he => hValid.2 e (List.mem_append_left _ he)⟩
      have hTail : ValidGraph n (input xs) :=
        ⟨hN.of_append_right, fun e he => hValid.2 e (List.mem_append_right _ he)⟩
      obtain ⟨hp, hLive, hSub, hSpec⟩ := hEach item (by simp)
      obtain ⟨hSubHead, hSpecHead⟩ := contractPiece_sparsifier item.1 hp hLive hHead hSub hSpec
      obtain ⟨hSubTail, hEnergy⟩ := ih hTail (fun j hj => hEach j (List.mem_cons_of_mem item hj))
      refine ⟨reweighted_append hValid.1 hSubHead hSubTail, fun x => ?_⟩
      obtain ⟨hL, hU⟩ := (spectralApprox_iff_energy hHead).mp hSpecHead x
      obtain ⟨hLt, hUt⟩ := hEnergy x
      simp only [weightedEnergy_append, mul_add]
      exact ⟨add_le_add hL hLt, add_le_add hU hUt⟩
  have hValid : ValidGraph n (input pieces) :=
    ⟨(hpartition.map Edge.id).nodup_iff.mpr hG.1, fun e he => hG.2 e (hpartition.mem_iff.mp he)⟩
  obtain ⟨hSub, hEnergy⟩ := combine pieces hValid hPieces
  refine ⟨⟨hSub.1, ?_⟩, (spectralApprox_iff_energy hG).mpr ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, hw, f, hf, hid, hends⟩ := hSub.2 e he
    exact ⟨hu, hv, hne, hw, f, hpartition.mem_iff.mp hf, hid, hends⟩
  · intro x
    simpa only [input, output, weightedEnergy_perm n hpartition x] using hEnergy x

theorem combined_expander_size_bound {A : ℝ} (pieces : List (ExpanderPiece × Graph))
    (hSize : ∀ item ∈ pieces, (item.2.length : ℝ) ≤ A * item.1.parent.length) :
    ((pieces.flatMap fun item => contractPiece item.1 item.2).length : ℝ) ≤
      A * ((pieces.map fun item => item.1.parent.length).sum : ℝ) := by
  induction pieces with
  | nil => simp
  | cons item pieces ih =>
    have hContract : ((contractPiece item.1 item.2).length : ℝ) ≤ item.2.length := by
      unfold contractPiece
      exact_mod_cast List.length_filterMap_le _ item.2
    have hHead := hContract.trans (hSize item (by simp))
    have hTail := ih (fun j hj => hSize j (List.mem_cons_of_mem item hj))
    simpa only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      Nat.cast_add, mul_add] using add_le_add hHead hTail

theorem degree_positive_through_serial_deletions {n T : ℕ} {φ ρ : ℝ}
    (graphs : ℕ → Graph) (u v : Fin n) (hρ : 0 ≤ ρ)
    (hStart : 0 < degree n (graphs 0) v)
    (hHigh : ∀ t ≤ T, ρ < degree n (graphs t) u)
    (hStep : ∀ t < T, degree n (graphs t) v ≤ degree n (graphs (t + 1)) v + 1)
    (hValid : ∀ t ≤ T, ExpanderInputs n φ ρ (graphs t)) :
    0 < degree n (graphs T) v := by
  have large (t : ℕ) (ht : t ≤ T) (hv : 0 < degree n (graphs t) v) :
      1 < degree n (graphs t) v := by
    have hRatio := (hValid t ht).2.2 u v hv
    by_contra! h
    exact (not_lt_of_ge (hRatio.trans (by simpa using mul_le_mul_of_nonneg_left h hρ)))
      (hHigh t ht)
  have positive (t : ℕ) (ht : t ≤ T) : 0 < degree n (graphs t) v := by
    induction t with
    | zero => exact hStart
    | succ t ih =>
      have hPrev : t < T := by omega
      have hLarge := large t hPrev.le (ih hPrev.le)
      linarith [hStep t hPrev]
  exact positive T le_rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal),
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length) ∧
  (∀ {n : ℕ} {ε : ℝ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {G H : Graph}
    (hG : ValidGraph p.parent.length G) (hContract : ValidGraph n (contractPiece p G))
    (hSub : ReweightedSubgraph p.parent.length G H)
    (hSpec : SpectralApprox p.parent.length ε G H),
    ReweightedSubgraph n (contractPiece p G) (contractPiece p H) ∧
      SpectralApprox n ε (contractPiece p G) (contractPiece p H)) ∧
  (∀ {n : ℕ} {ε : ℝ} {G : Graph}
    (hG : ValidGraph n G) (pieces : List (ExpanderPiece × Graph))
    (hpartition : (pieces.flatMap fun item => contractPiece item.1 item.1.live).Perm G)
    (hPieces : ∀ item ∈ pieces,
      (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
      ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
      SpectralApprox item.1.parent.length ε item.1.live item.2),
    ReweightedSubgraph n G (pieces.flatMap fun item => contractPiece item.1 item.2) ∧
      SpectralApprox n ε G (pieces.flatMap fun item => contractPiece item.1 item.2)) ∧
  (∀ {A : ℝ} (pieces : List (ExpanderPiece × Graph))
    (hSize : ∀ item ∈ pieces, (item.2.length : ℝ) ≤ A * item.1.parent.length),
    ((pieces.flatMap fun item => contractPiece item.1 item.2).length : ℝ) ≤
      A * ((pieces.map fun item => item.1.parent.length).sum : ℝ)) ∧
  (∀ {n T : ℕ} {φ ρ : ℝ}
    (graphs : ℕ → Graph) (u v : Fin n) (hρ : 0 ≤ ρ)
    (hStart : 0 < degree n (graphs 0) v)
    (hHigh : ∀ t ≤ T, ρ < degree n (graphs t) u)
    (hStep : ∀ t < T, degree n (graphs t) v ≤ degree n (graphs (t + 1)) v + 1)
    (hValid : ∀ t ≤ T, ExpanderInputs n φ ρ (graphs t)),
    0 < degree n (graphs T) v) :=
  ⟨@sparsifierSpec_of_perm,
    @contractPiece_sparsifier,
    @combine_expander_sparsifiers,
    @combined_expander_size_bound,
    @degree_positive_through_serial_deletions⟩

#print axioms solution
