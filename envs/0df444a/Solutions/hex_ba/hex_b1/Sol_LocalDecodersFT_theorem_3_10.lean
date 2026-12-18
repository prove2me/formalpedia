-- Prove2me | solution 1 for LocalDecodersFT.theorem_3_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:19.644785+00:00
-- url     : https://prove2.me/submissions/c78136e0-5737-4bcc-8021-ad0b665af646

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open LocalDecodersFT

namespace LocalDecodersFT
namespace T310

variable {D ne nm q L : ℕ}

lemma tdist_comm (x y : Site D L) : tdist x y = tdist y x := by
  unfold tdist
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

lemma qdist_comm (u v : Qb D L ne) : qdist u v = qdist v u := tdist_comm _ _

lemma le_diam {α : Type*} [DecidableEq α] (d : α → α → ℕ) {C : Finset α} {u v : α}
    (hu : u ∈ C) (hv : v ∈ C) : d u v ≤ diam d C := by
  unfold diam
  exact (Finset.le_sup (f := fun v => d u v) hv).trans
    (Finset.le_sup (f := fun u => C.sup fun v => d u v) hu)

lemma netCorr_zero (A : CARule D ne nm q) (mu : ℝ) (hdec : A.ClusterDecouplingWith L mu) :
    A.netCorr L 0 = 0 := by
  have h := hdec 1 le_rfl 0 0 (fun qb h => absurd rfl h)
  have hr : ∀ B : Set (Site D L), CARule.restrict (0 : Qb D L ne → ZMod 2) B = 0 := by
    intro B
    funext qb
    simp [CARule.restrict]
  rw [hr, hr] at h
  have h2 : A.netCorr L 0 + A.netCorr L 0 = A.netCorr L 0 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

/-- one application of cluster decoupling: a `(W, B)`-cluster `C` of `M` with `B ≥ (1+μ) W`
splits off. -/
lemma decouple_step (A : CARule D ne nm q) (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (M C : Finset (Qb D L ne)) (W B : ℝ)
    (hC : IsCluster qdist M C W B) (hW : 1 ≤ W) (hWB : (1 + mu) * W ≤ B) :
    A.netCorr L (indicator M) = A.netCorr L (indicator C) + A.netCorr L (indicator (M \ C)) := by
  classical
  obtain ⟨⟨v0, hv0⟩, hCM, hdiam, hsep⟩ := hC
  set x := v0.1
  have hin : ∀ u ∈ C, (tdist x u.1 : ℝ) ≤ W := by
    intro u hu
    have h1 : qdist v0 u ≤ diam qdist C := le_diam qdist hv0 hu
    have h2 : (qdist v0 u : ℝ) ≤ diam qdist C := by exact_mod_cast h1
    exact h2.trans hdiam
  have hout : ∀ u ∈ M \ C, mu * W < (tdist x u.1 : ℝ) := by
    intro u hu
    have h1 := hsep u hu v0 hv0
    have h2 : (tdist x u.1 : ℝ) = (qdist u v0 : ℝ) := by
      rw [qdist_comm]
      rfl
    rw [h2]
    have h3 : mu * W < B := by nlinarith
    linarith
  have hball_in : ∀ u ∈ C, u.1 ∈ ball x W := fun u hu => hin u hu
  have hball_in' : ∀ u ∈ C, u.1 ∈ ball x (mu * W) := by
    intro u hu
    have := hin u hu
    show (tdist x u.1 : ℝ) ≤ mu * W
    nlinarith
  have hball_out : ∀ u ∈ M \ C, u.1 ∉ ball x (mu * W) := by
    intro u hu h
    have := hout u hu
    have h' : (tdist x u.1 : ℝ) ≤ mu * W := h
    linarith
  have hball_out' : ∀ u ∈ M \ C, u.1 ∉ ball x W := by
    intro u hu h
    have := hout u hu
    have h' : (tdist x u.1 : ℝ) ≤ W := h
    nlinarith
  have hann : ∀ qb, indicator M qb ≠ 0 → qb.1 ∉ ball x (mu * W) \ ball x W := by
    intro qb hqb hmem
    have hqM : qb ∈ M := by
      by_contra h
      apply hqb
      simp [indicator, h]
    by_cases hqC : qb ∈ C
    · exact hmem.2 (hball_in qb hqC)
    · exact hball_out qb (Finset.mem_sdiff.mpr ⟨hqM, hqC⟩) hmem.1
  have h := hdec W hW x (indicator M) hann
  have e1 : CARule.restrict (indicator M) (ball x W) = indicator C := by
    funext qb
    simp only [CARule.restrict, indicator]
    by_cases hqC : qb ∈ C
    · rw [if_pos (hball_in qb hqC), if_pos (hCM hqC), if_pos hqC]
    · rw [if_neg hqC]
      by_cases hqM : qb ∈ M
      · rw [if_neg (hball_out' qb (Finset.mem_sdiff.mpr ⟨hqM, hqC⟩))]
      · split_ifs <;> rfl
  have e2 : CARule.restrict (indicator M) (ball x (mu * W))ᶜ = indicator (M \ C) := by
    funext qb
    simp only [CARule.restrict, indicator]
    by_cases hqC : qb ∈ C
    · have : qb ∉ M \ C := fun h => (Finset.mem_sdiff.mp h).2 hqC
      rw [if_neg this, if_neg (fun h => h (hball_in' qb hqC))]
    · by_cases hqM : qb ∈ M
      · have hd : qb ∈ M \ C := Finset.mem_sdiff.mpr ⟨hqM, hqC⟩
        rw [if_pos hd, if_pos (Set.mem_compl (hball_out qb hd)), if_pos hqM]
      · have : qb ∉ M \ C := fun h => hqM (Finset.mem_sdiff.mp h).1
        rw [if_neg this, if_neg hqM]
        split_ifs <;> rfl
  rw [h, e1, e2]

lemma cluster_eq_or_disj {α : Type*} [DecidableEq α] (d : α → α → ℕ) (M C1 C2 : Finset α)
    (W B : ℝ) (hWB : W < B) (h1 : IsCluster d M C1 W B) (h2 : IsCluster d M C2 W B)
    (hne : C1 ≠ C2) : Disjoint C1 C2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  apply hne
  obtain ⟨_, hC1M, hd1, hs1⟩ := h1
  obtain ⟨_, hC2M, hd2, hs2⟩ := h2
  apply Finset.Subset.antisymm
  · intro u hu
    by_contra hu2
    have hsep := hs2 u (Finset.mem_sdiff.mpr ⟨hC1M hu, hu2⟩) v hv2
    have hdu : (d u v : ℝ) ≤ diam d C1 := by exact_mod_cast le_diam d hu hv1
    linarith
  · intro u hu
    by_contra hu1
    have hsep := hs1 u (Finset.mem_sdiff.mpr ⟨hC2M hu, hu1⟩) v hv1
    have hdu : (d u v : ℝ) ≤ diam d C2 := by exact_mod_cast le_diam d hu hv2
    linarith

/-- splitting off all the clusters of one level -/
lemma level_step (A : CARule D ne nm q) (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (β γ : ℝ) (n : ℕ) (N : Finset (Qb D L ne)) (k : ℕ)
    (hW : 1 ≤ wScale β n k) (hWB : (1 + mu) * wScale β n k ≤ bScale β γ n k) :
    A.netCorr L (indicator (levelSet qdist β γ n N k)) =
      ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) +
        A.netCorr L (indicator (levelSet qdist β γ n N (k + 1))) := by
  classical
  set M := levelSet qdist β γ n N k with hM
  set W := wScale β n k
  set B := bScale β γ n k
  have hWB' : W < B := by nlinarith
  have hclus : ∀ C ∈ kClusters qdist β γ n N k, IsCluster qdist M C W B := by
    intro C hC
    unfold kClusters at hC
    exact (Finset.mem_filter.mp hC).2
  have key : ∀ cs : Finset (Finset (Qb D L ne)), cs ⊆ kClusters qdist β γ n N k →
      A.netCorr L (indicator M) =
        (∑ C ∈ cs, A.netCorr L (indicator C)) + A.netCorr L (indicator (M \ cs.biUnion id)) := by
    intro cs
    refine Finset.induction_on cs ?_ ?_
    · intro _
      simp
    · intro C cs hC ih hsub
      have hCk : C ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_self _ _)
      have ih' := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have hCcl := hclus C hCk
      have hdisj : ∀ C' ∈ cs, Disjoint C C' := by
        intro C' hC'
        have hC'k : C' ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_of_mem hC')
        exact cluster_eq_or_disj qdist M C C' W B hWB' hCcl (hclus C' hC'k)
          (fun h => hC (h ▸ hC'))
      have hCcl' : IsCluster qdist (M \ cs.biUnion id) C W B := by
        obtain ⟨hne, hCM, hd, hs⟩ := hCcl
        refine ⟨hne, ?_, hd, ?_⟩
        · intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨hCM hu, ?_⟩
          rw [Finset.mem_biUnion]
          rintro ⟨C', hC', huC'⟩
          exact Finset.disjoint_left.mp (hdisj C' hC') hu huC'
        · intro u hu v hv
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
          exact hs u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2⟩) v hv
      have hstep := decouple_step A mu hmu hdec (M \ cs.biUnion id) C W B hCcl' hW hWB
      have hset : (M \ cs.biUnion id) \ C = M \ (insert C cs).biUnion id := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id]
        constructor
        · rintro ⟨⟨huM, hu1⟩, hu2⟩
          refine ⟨huM, ?_⟩
          rintro ⟨C', hC' | hC', huC'⟩
          · exact hu2 (hC' ▸ huC')
          · exact hu1 ⟨C', hC', huC'⟩
        · rintro ⟨huM, hu⟩
          exact ⟨⟨huM, fun ⟨C', hC', huC'⟩ => hu ⟨C', Or.inr hC', huC'⟩⟩,
            fun huC => hu ⟨C, Or.inl rfl, huC⟩⟩
      rw [Finset.sum_insert hC, ih', hstep, hset]
      abel
  have hlast : M \ (kClusters qdist β γ n N k).biUnion id = levelSet qdist β γ n N (k + 1) := by
    ext u
    rw [levelSet, ← hM, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    simp only [id]
    constructor
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      apply hu
      refine ⟨C, ?_, huC⟩
      unfold kClusters
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hC.2.1, hC⟩
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      exact hu ⟨C, hclus C hC, huC⟩
  rw [key _ (Finset.Subset.refl _), hlast]

theorem main (A : CARule D ne nm q) [NeZero L] (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne)) (K : ℕ) (hK : levelSet qdist β γ n N K = ∅) :
    A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K, ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) := by
  classical
  have hn : (1 : ℝ) ≤ n := by
    have := hpar.2.2.1
    exact_mod_cast this
  have hβ : 0 < β := hpar.1
  have hW : ∀ k, 1 ≤ wScale β n k := by
    intro k
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn
    unfold wScale at hw0 ⊢
    simp only [pow_zero, mul_one] at hw0
    nlinarith
  have key : ∀ K' : ℕ, A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K', ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) +
        A.netCorr L (indicator (levelSet qdist β γ n N K')) := by
    intro K'
    induction K' with
    | zero => simp [levelSet]
    | succ K' ih =>
      rw [ih, level_step A mu hmu hdec β γ n N K' (hW K') (hbw K'), Finset.sum_range_succ]
      abel
  rw [key K, hK]
  have h0 : indicator (∅ : Finset (Qb D L ne)) = 0 := by
    funext qb
    simp [indicator]
  rw [h0, netCorr_zero A mu hdec, add_zero]

end T310
end LocalDecodersFT

theorem solution {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne)) (K : ℕ) (hK : levelSet qdist β γ n N K = ∅) :
    A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K, ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) :=
  LocalDecodersFT.T310.main A mu hmu hdec β γ n hpar hbw hw0 N K hK
