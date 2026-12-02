-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.per_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:10.620453+00:00
-- url     : https://prove2.me/submissions/18c62e5d-5578-4409-9f1a-31001bbe8a4d

import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Theorems.hex_db.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_appr_shift
import Theorems.hex_14.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_dim_of_minimal
import Theorems.hex_0c.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_of_tdeg_le
import Theorems.hex_8e.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_irrel
import Theorems.hex_70.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_mono
import Theorems.hex_22.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_pos
import Theorems.hex_c7.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_finite_mPiece
import Theorems.hex_5d.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_lg_nonneg
import Theorems.hex_c2.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_lg_step
import Theorems.hex_6a.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_pow_tdeg_mono
import Theorems.hex_a8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tdeg_sub_le
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {L : ℝ} {m p : ℕ} (hp : p.Prime) {W : Ideal (MRing ι)} [hWp : W.IsPrime]
    (hWm : IsMultiHomogIdeal W) (hpW : (p : MRing ι) ∈ W)
    (hdim : ringKrullDim (MRing ι ⧸ W) = ((m + 1 + Fintype.card K : ℕ) : WithBot ℕ∞))
    {s : MRing ι} {cs : K → ℕ} (hs : IsMultiHomog s cs) (hsW : s ∉ W)
    (IH : ∀ W' : Ideal (MRing ι), IsMultiProjPrime W' → (p : MRing ι) ∈ W' →
      ringKrullDim (MRing ι ⧸ W') = ((m + Fintype.card K : ℕ) : WithBot ℕ∞) →
      HAsymp L m W' ∧ SymmAt m W')
    {q : Ideal (MRing ι)} (hq : q.IsPrime) (hqm : IsMultiHomogIdeal q)
    (hJq : W ⊔ Ideal.span {s} ≤ q) (c : K → ℕ) :
    ∃ (a₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : K → ℕ, (∀ k, a₀ ≤ a k) →
      |lg q (a - c) - (if q ∈ divSupp W s then appr L m q a else 0)| ≤
        C * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
  classical
  have hpq : (p : MRing ι) ∈ q := hJq (Ideal.mem_sup_left hpW)
  by_cases hrel : IsRelevant q
  swap
  · have hnot : q ∉ divSupp W s := fun h => hrel h.2
    simp only [IsRelevant, not_forall, not_exists, not_not] at hrel
    obtain ⟨k, hk⟩ := hrel
    refine ⟨1 + tdeg c, 0, le_rfl, fun a ha => ?_⟩
    have hpos : 0 < (a - c) k := (le_of_tdeg_le ha k).2
    rw [if_neg hnot, lg, card_mPiece_irrel hk hpos]
    simp
  by_cases hmin : q ∈ divSupp W s
  · have hqd := dim_of_minimal hsW hmin.1 hdim
    obtain ⟨⟨a₀', C', hC', hIH⟩, hS⟩ := IH q ⟨hq, hqm, hrel⟩ hpq hqd
    obtain ⟨K', hK', hsh⟩ := appr_shift L m q hS c
    refine ⟨a₀' + tdeg c, C' + K', by positivity, fun a ha => ?_⟩
    rw [if_pos hmin]
    have h1 := hIH (a - c) fun k => (le_of_tdeg_le ha k).2
    have h2 := hsh a fun k => (le_of_tdeg_le ha k).1
    have hmono := pow_tdeg_mono (tdeg_sub_le a c) (m - 1)
    have hm : (0 : ℝ) ≤ m := by positivity
    calc |lg q (a - c) - appr L m q a|
        ≤ |lg q (a - c) - appr L m q (a - c)| + |appr L m q a - appr L m q (a - c)| := by
          rw [abs_sub_comm (appr L m q a)]
          exact abs_sub_le _ _ _
      _ ≤ C' * m * ((tdeg (a - c) : ℝ) + 1) ^ (m - 1) + K' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) :=
          add_le_add h1 h2
      _ ≤ C' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) + K' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
          gcongr
      _ = (C' + K') * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by ring
  · have hnmin : q ∉ (W ⊔ Ideal.span {s}).minimalPrimes := fun h => hmin ⟨h, hrel⟩
    obtain ⟨W', hW', hW'q⟩ := Ideal.exists_minimalPrimes_le hJq
    have hne : W' ≠ q := fun h => hnmin (h ▸ hW')
    have hW'p : W'.IsPrime := hW'.1.1
    have hW'rel : IsRelevant W' := fun k => by
      obtain ⟨i, hi⟩ := hrel k
      exact ⟨i, fun h => hi (hW'q h)⟩
    have hW'm : IsMultiHomogIdeal W' := isMultiHomogIdeal_of_mem_minimalPrimes hWm hs hW'
    have hpW' : (p : MRing ι) ∈ W' := hW'.1.2 (Ideal.mem_sup_left hpW)
    have hW'd := dim_of_minimal hsW hW' hdim
    obtain ⟨⟨a₀', C', hC', hIH⟩, hS⟩ := IH W' ⟨hW'p, hW'm, hW'rel⟩ hpW' hW'd
    obtain ⟨S, hS', hqS⟩ := hqm
    have hex : ∃ g ∈ S, g ∉ W' := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      apply hne
      refine le_antisymm hW'q ?_
      rw [hqS]
      exact Ideal.span_le.mpr h
    obtain ⟨g, hgS, hgW'⟩ := hex
    obtain ⟨c', hgc'⟩ := hS' g hgS
    have hgq : g ∈ q := hqS ▸ Ideal.subset_span hgS
    obtain ⟨K', hK', hsh⟩ := appr_shift L m W' hS c'
    refine ⟨a₀' + tdeg c' + tdeg c, 2 * C' + K', by positivity, fun a ha => ?_⟩
    rw [if_neg hmin, sub_zero, abs_of_nonneg (lg_nonneg _ _)]
    set x := a - c with hxdef
    have hx : ∀ k, c' k ≤ x k ∧ a₀' ≤ (x - c') k := fun k =>
      le_of_tdeg_le (fun k => (le_of_tdeg_le ha k).2) k
    have hmono : lg q x ≤ lg (W' ⊔ Ideal.span {g}) x := by
      have hfin := finite_mPiece (W' ⊔ Ideal.span {g}) x hp.pos (Ideal.mem_sup_left hpW')
      have hle : W' ⊔ Ideal.span {g} ≤ q :=
        sup_le hW'q ((Ideal.span_singleton_le_iff_mem _).mpr hgq)
      have := card_mPiece_mono hle x
      unfold lg
      exact Real.log_le_log (by exact_mod_cast card_mPiece_pos q x hp.pos hpq)
        (by exact_mod_cast this)
    have hstep := lg_step hW'm hgc' (q := W')
      (fun g' => ⟨fun h => W'.mul_mem_right _ h, fun h => (hW'p.mem_or_mem h).resolve_right hgW'⟩)
      (a := x) (fun k => (hx k).1) hp.pos hpW'
    have hx0 : ∀ k, a₀' ≤ x k := fun k => le_trans (hx k).2 (Nat.sub_le _ _)
    have h1 := hIH x hx0
    have h2 := hIH (x - c') fun k => (hx k).2
    have h3 := hsh x fun k => (hx k).1
    have hm1 := pow_tdeg_mono (tdeg_sub_le a c) (m - 1)
    have hm2 := pow_tdeg_mono ((tdeg_sub_le x c').trans (tdeg_sub_le a c)) (m - 1)
    have hm : (0 : ℝ) ≤ m := by positivity
    have e1 := le_abs_self (lg W' x - appr L m W' x)
    have e2 := le_abs_self (appr L m W' x - appr L m W' (x - c'))
    have e3 := neg_abs_le (lg W' (x - c') - appr L m W' (x - c'))
    have b1 : C' * m * ((tdeg x : ℝ) + 1) ^ (m - 1) ≤ C' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
      gcongr
    have b2 : C' * m * ((tdeg (x - c') : ℝ) + 1) ^ (m - 1) ≤ C' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
      gcongr
    have b3 : K' * m * ((tdeg x : ℝ) + 1) ^ (m - 1) ≤ K' * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
      gcongr
    nlinarith
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
