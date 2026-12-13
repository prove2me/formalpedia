-- Prove2me | solution 1 for Erdos910.Rudin.Chains.Stage.not_isPreconnected_diff_cut
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:09.288089+00:00
-- url     : https://prove2.me/submissions/438e32fd-4585-497d-87de-9f8b810267b0

import Mathlib
import Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

theorem Stage.isCompact_image {S : Stage E} {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (hsr : s ⊆ rect S.L) : IsCompact (S.φ '' s) :=
  hs.image_of_continuousOn (S.emb.cont.mono hsr)

end Chains

namespace Plane

open Chains

end Plane

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]
theorem solution (S : Stage E) {K : Set E}
    (hK : K ⊆ S.φ '' rect S.L) {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < S.L) {p q : E}
    (hp : p ∈ K) (hp0 : p ∈ S.φ '' slink 0) (hq : q ∈ K) (hq1 : q ∈ S.φ '' slink (S.L - 1)) :
    ¬ IsPreconnected (K \ (K ∩ S.cut x₀)) := by
  have hL : 1 ≤ S.L := by have := S.lt; omega
  have hLr : ((S.L - 1 : ℕ) : ℝ) = S.L - 1 := by rw [Nat.cast_sub hL]; simp
  set t := S.φ '' (Icc 0 x₀ ×ˢ Icc 0 1)
  set t' := S.φ '' (Icc x₀ S.L ×ˢ Icc 0 1)
  have htr : Icc 0 x₀ ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl
  have ht'r : Icc x₀ S.L ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (Icc_subset_Icc (by linarith) le_rfl) subset_rfl
  have hcutr : {x₀} ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (singleton_subset_iff.2 ⟨by linarith, by linarith⟩) subset_rfl
  have hnot : ∀ {r : ℝ × ℝ}, r ∈ rect S.L → r.1 ≠ x₀ → S.φ r ∉ S.cut x₀ := by
    rintro r hr hrx ⟨r', ⟨hr'x, hr'y⟩, hrr'⟩
    rw [mem_singleton_iff] at hr'x
    have := S.emb.inj (hcutr ⟨mem_singleton_iff.2 hr'x, hr'y⟩) hr hrr'
    exact hrx (this ▸ hr'x)
  rw [isPreconnected_closed_iff]
  intro H
  obtain ⟨y, ⟨hyK, hyF⟩, hyt, hyt'⟩ := H t t'
    (Stage.isCompact_image (isCompact_Icc.prod isCompact_Icc) htr).isClosed
    (Stage.isCompact_image (isCompact_Icc.prod isCompact_Icc) ht'r).isClosed
    (by
      rintro y ⟨hyK, -⟩
      obtain ⟨r, ⟨⟨hr0, hrL⟩, hry⟩, rfl⟩ := hK hyK
      rcases le_total r.1 x₀ with h | h
      · exact Or.inl ⟨r, ⟨⟨hr0, h⟩, hry⟩, rfl⟩
      · exact Or.inr ⟨r, ⟨⟨h, hrL⟩, hry⟩, rfl⟩)
    (by
      obtain ⟨r, ⟨⟨hr0, hr1⟩, hry⟩, rfl⟩ := hp0
      refine ⟨S.φ r, ⟨hp, fun h => hnot (slink_subset_rect (i := 0) (L := S.L) (by omega) ⟨⟨hr0, hr1⟩, hry⟩)
        ?_ h.2⟩, r, ⟨⟨by simpa using hr0, by simp at hr1; linarith⟩, hry⟩, rfl⟩
      simp at hr1; intro h; linarith)
    (by
      obtain ⟨r, hmem, rfl⟩ := hq1
      have hrr := slink_subset_rect (i := S.L - 1) (L := S.L) (by omega) hmem
      obtain ⟨⟨hr0, hr1⟩, hry⟩ := hmem
      rw [hLr] at hr0 hr1
      refine ⟨S.φ r, ⟨hq, fun h => hnot hrr ?_ h.2⟩, r, ⟨⟨by linarith, by linarith⟩, hry⟩, rfl⟩
      intro h; linarith)
  apply hyF ⟨hyK, ?_⟩
  have : t ∩ t' = S.cut x₀ := by
    rw [Stage.cut, ← S.emb.inj.image_inter htr ht'r]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, hy⟩, ⟨⟨h2, _⟩, _⟩⟩; exact ⟨le_antisymm h1 h2, hy⟩
    · rintro ⟨rfl, hy⟩; exact ⟨⟨⟨by linarith, le_rfl⟩, hy⟩, ⟨⟨le_rfl, by linarith⟩, hy⟩⟩
  exact this ▸ ⟨hyt, hyt'⟩
