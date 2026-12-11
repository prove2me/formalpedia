-- Prove2me | solution 1 for FeldmanNissan2026.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:02:22.920156+00:00
-- url     : https://prove2.me/submissions/96c762aa-4a7e-476a-8d69-49b80169d806

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FNAux

open FeldmanNissan2026

variable {m : ℕ}

theorem val_mono (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) {A B : Finset (Fin m)} (h : A ⊆ B) :
    val v A ≤ val v B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

theorem val_add_sdiff (v : Fin m → ℝ) {C S : Finset (Fin m)} (h : C ⊆ S) :
    val v C + val v (S \ C) = val v S := by
  unfold val
  rw [add_comm]
  exact Finset.sum_sdiff h

theorem val_two (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) {C : Finset (Fin m)} {e1 e2 : Fin m}
    (h1 : e1 ∈ C) (h2 : e2 ∈ C) (h12 : e1 ≠ e2) : v e1 + v e2 ≤ val v C := by
  have hsub : ({e1, e2} : Finset (Fin m)) ⊆ C := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle := val_mono v hv hsub
  have e : val v {e1, e2} = v e1 + v e2 := by
    unfold val
    exact Finset.sum_pair h12
  linarith

theorem val_three (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) {C : Finset (Fin m)} {e1 e2 e3 : Fin m}
    (h1 : e1 ∈ C) (h2 : e2 ∈ C) (h3 : e3 ∈ C) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) :
    v e1 + v e2 + v e3 ≤ val v C := by
  have hsub : ({e1, e2, e3} : Finset (Fin m)) ⊆ C := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hle := val_mono v hv hsub
  have e : val v {e1, e2, e3} = v e1 + v e2 + v e3 := by
    unfold val
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ring
  linarith

/-- Case 1 of Lemma 4.3: the side containing the big good `h`. -/
theorem case1_core (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (Xi Xj : Finset (Fin m))
    (hd : Disjoint Xi Xj) (g : Fin m) (hg : g ∈ Xj) (hmin : ∀ g' ∈ Xj, v g ≤ v g')
    (h : Fin m) (hh : h ∈ Xi) (C : Finset (Fin m)) (hC : C ⊆ Xi ∪ Xj) (hhC : h ∈ C) :
    val v C ≤ val v Xi ∨
      val v ((Xi ∪ Xj) \ C) ≤ val v Xi + val v (Xj.erase g) - v h := by
  by_cases hex : ∃ u ∈ Xj, u ∈ C
  · right
    obtain ⟨u, huX, huC⟩ := hex
    have hne : h ≠ u := fun e => Finset.disjoint_left.1 hd hh (e ▸ huX)
    have h2 := val_two v hv hhC huC hne
    have h3 := val_add_sdiff v hC
    have h4 : val v (Xi ∪ Xj) = val v Xi + val v Xj := by
      unfold val; exact Finset.sum_union hd
    have h5 : val v Xj = val v (Xj.erase g) + v g := by
      unfold val; exact (Finset.sum_erase_add _ _ hg).symm
    have h6 := hmin u huX
    linarith
  · left
    apply val_mono v hv
    intro c hc
    rcases Finset.mem_union.1 (hC hc) with h1 | h1
    · exact h1
    · exact absurd ⟨c, h1, hc⟩ hex

/-- Case 2 of Lemma 4.3: the side containing the least good `g` of `X_j`. -/
theorem case2_core (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (Xi Xj : Finset (Fin m))
    (hd : Disjoint Xi Xj) (g : Fin m) (hg : g ∈ Xj) (hmin : ∀ g' ∈ Xj, v g ≤ v g')
    (h1 h2 : Fin m) (hh1 : h1 ∈ Xi) (hh2 : h2 ∈ Xi) (h12 : h1 ≠ h2)
    (hv1 : v g ≤ v h1) (hv2 : v g ≤ v h2)
    (C : Finset (Fin m)) (hC : C ⊆ Xi ∪ Xj) (hgC : g ∈ C) :
    min (val v C) (val v ((Xi ∪ Xj) \ C)) ≤ val v Xi ∨
      min (val v C) (val v ((Xi ∪ Xj) \ C)) ≤ val v Xi + val v (Xj.erase g) - 2 * v g := by
  have hsum := val_add_sdiff v hC
  have hS : val v (Xi ∪ Xj) = val v Xi + val v Xj := by
    unfold val; exact Finset.sum_union hd
  have hXj : val v Xj = val v (Xj.erase g) + v g := by
    unfold val; exact (Finset.sum_erase_add _ _ hg).symm
  have hcross : ∀ p ∈ Xi, ∀ q ∈ Xj, p ≠ q :=
    fun p hp q hq e => Finset.disjoint_left.1 hd hp (e ▸ hq)
  have hmemD : ∀ z, z ∈ Xi ∪ Xj → z ∉ C → z ∈ (Xi ∪ Xj) \ C :=
    fun z hz hzc => Finset.mem_sdiff.2 ⟨hz, hzc⟩
  have hml := min_le_left (val v C) (val v ((Xi ∪ Xj) \ C))
  have hmr := min_le_right (val v C) (val v ((Xi ∪ Xj) \ C))
  by_cases hex : ∃ u ∈ Xj, u ∈ C ∧ u ≠ g
  · obtain ⟨u, huX, huC, hug⟩ := hex
    have hxu := hmin u huX
    by_cases hc1 : h1 ∈ C
    · right
      have h3 := val_three v hv hc1 hgC huC (hcross h1 hh1 g hg) (hcross h1 hh1 u huX)
        (Ne.symm hug)
      linarith
    · by_cases hc2 : h2 ∈ C
      · right
        have h3 := val_three v hv hc2 hgC huC (hcross h2 hh2 g hg) (hcross h2 hh2 u huX)
          (Ne.symm hug)
        linarith
      · have hd1 : h1 ∈ (Xi ∪ Xj) \ C := hmemD h1 (Finset.mem_union_left _ hh1) hc1
        have hd2 : h2 ∈ (Xi ∪ Xj) \ C := hmemD h2 (Finset.mem_union_left _ hh2) hc2
        by_cases hall : ∀ u' ∈ Xj, u' ∈ C
        · left
          have hle : val v ((Xi ∪ Xj) \ C) ≤ val v Xi := by
            apply val_mono v hv
            intro z hz
            rw [Finset.mem_sdiff] at hz
            rcases Finset.mem_union.1 hz.1 with hz1 | hz1
            · exact hz1
            · exact absurd (hall z hz1) hz.2
          linarith
        · right
          rw [not_forall] at hall
          obtain ⟨u', hu'⟩ := hall
          rw [Classical.not_imp] at hu'
          obtain ⟨hu'X, hu'C⟩ := hu'
          have hu'D : u' ∈ (Xi ∪ Xj) \ C := hmemD u' (Finset.mem_union_right _ hu'X) hu'C
          have h3 := val_three v hv hd1 hd2 hu'D h12 (hcross h1 hh1 u' hu'X)
            (hcross h2 hh2 u' hu'X)
          have h4 := hmin u' hu'X
          linarith
  · by_cases hc : h1 ∈ C ∧ h2 ∈ C
    · right
      have h3 := val_three v hv hc.1 hc.2 hgC h12 (hcross h1 hh1 g hg) (hcross h2 hh2 g hg)
      linarith
    · left
      have hex2 : ∃ t ∈ Xi, t ∉ C ∧ v g ≤ v t := by
        by_cases hc1 : h1 ∈ C
        · exact ⟨h2, hh2, fun hc2 => hc ⟨hc1, hc2⟩, hv2⟩
        · exact ⟨h1, hh1, hc1, hv1⟩
      obtain ⟨t, htX, htC, hvt⟩ := hex2
      have hsub : C ⊆ insert g (Xi.erase t) := by
        intro c hcC
        rcases Finset.mem_union.1 (hC hcC) with hc1 | hc1
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => htC (e ▸ hcC), hc1⟩)
        · by_cases hcg : c = g
          · rw [hcg]; exact Finset.mem_insert_self _ _
          · exact absurd ⟨c, hc1, hcC, hcg⟩ hex
      have h6 := val_mono v hv hsub
      have h7 : val v (insert g (Xi.erase t)) = v g + val v (Xi.erase t) := by
        unfold val
        exact Finset.sum_insert (fun hmem =>
          Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hmem) hg)
      have h8 : val v Xi = val v (Xi.erase t) + v t := by
        unfold val; exact (Finset.sum_erase_add _ _ htX).symm
      linarith

end FNAux

open FeldmanNissan2026

theorem solution {m n : ℕ} (v : Fin n → Fin m → ℝ) (hv : Nonneg v) (X : Fin m → Fin n) (β : ℝ)
    (hβ1 : 2 / 3 ≤ β) (hβ2 : β ≤ 1) (hX : IsEFX v β X) (i j : Fin n) (hij : i ≠ j) (g : Fin m)
    (hg : g ∈ bundle X j) (hmin : ∀ g' ∈ bundle X j, v i g ≤ v i g')
    (hc : (∃ h ∈ bundle X i, β * val (v i) ((bundle X j).erase g) ≤ v i h) ∨
      (∃ h₁ ∈ bundle X i, ∃ h₂ ∈ bundle X i, h₁ ≠ h₂ ∧ v i g ≤ v i h₁ ∧ v i g ≤ v i h₂)) :
    5 * β / (3 * (1 + β)) * mu2 (v i) (bundle X i ∪ bundle X j) ≤ val (v i) (bundle X i) := by
  have hβ0 : 0 < β := by linarith
  have hvi : ∀ g, 0 ≤ v i g := hv i
  have hd : Disjoint (bundle X i) (bundle X j) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hij (hz1.symm.trans hz2)
  have hefx := hX i j hij g hg
  have ha0 : 0 ≤ val (v i) (bundle X i) := Finset.sum_nonneg (fun z _ => hvi z)
  have hw0 : 0 ≤ val (v i) ((bundle X j).erase g) := Finset.sum_nonneg (fun z _ => hvi z)
  have hx0 : 0 ≤ v i g := hvi g
  have hS : val (v i) (bundle X i ∪ bundle X j) =
      val (v i) (bundle X i) + val (v i) (bundle X j) := by
    unfold val; exact Finset.sum_union hd
  have hXj : val (v i) (bundle X j) = val (v i) ((bundle X j).erase g) + v i g := by
    unfold val; exact (Finset.sum_erase_add _ _ hg).symm
  have hkey : ∀ C ∈ (bundle X i ∪ bundle X j).powerset,
      5 * β * min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
        3 * (1 + β) * val (v i) (bundle X i) := by
    intro C hCp
    have hC := Finset.mem_powerset.1 hCp
    have hD : (bundle X i ∪ bundle X j) \ C ⊆ bundle X i ∪ bundle X j := Finset.sdiff_subset
    have hDD : (bundle X i ∪ bundle X j) \ ((bundle X i ∪ bundle X j) \ C) = C :=
      Finset.sdiff_sdiff_eq_self hC
    have htot := FNAux.val_add_sdiff (v i) hC
    have hml := min_le_left (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C))
    have hmr := min_le_right (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C))
    have hbase : ∀ t : ℝ, t ≤ val (v i) (bundle X i) →
        5 * β * t ≤ 3 * (1 + β) * val (v i) (bundle X i) := by
      intro t ht
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 2 * β) ha0,
        mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ 5 * β)]
    rcases hc with ⟨h, hh, hhv⟩ | ⟨h1, hh1, h2, hh2, h12, hv1, hv2⟩
    · -- Case 1
      have hcore : min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            val (v i) (bundle X i) ∨
          min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            val (v i) (bundle X i) + val (v i) ((bundle X j).erase g) - v i h := by
        by_cases hhC : h ∈ C
        · rcases FNAux.case1_core (v i) hvi _ _ hd g hg hmin h hh C hC hhC with h' | h'
          · left; exact le_trans hml h'
          · right; exact le_trans hmr h'
        · have hhD : h ∈ (bundle X i ∪ bundle X j) \ C :=
            Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hh, hhC⟩
          rcases FNAux.case1_core (v i) hvi _ _ hd g hg hmin h hh _ hD hhD with h' | h'
          · left; exact le_trans hmr h'
          · right
            rw [hDD] at h'
            exact le_trans hml h'
      rcases hcore with h' | h'
      · exact hbase _ h'
      · have h'' : min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            val (v i) (bundle X i) + val (v i) ((bundle X j).erase g) -
              β * val (v i) ((bundle X j).erase g) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h'' (by linarith : (0 : ℝ) ≤ 5 * β),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) (sub_nonneg.2 hefx),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * β - 2) ha0]
    · -- Case 2
      have hcore : min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            val (v i) (bundle X i) ∨
          min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            val (v i) (bundle X i) + val (v i) ((bundle X j).erase g) - 2 * v i g := by
        by_cases hgC : g ∈ C
        · exact FNAux.case2_core (v i) hvi _ _ hd g hg hmin h1 h2 hh1 hh2 h12 hv1 hv2 C hC hgC
        · have hgD : g ∈ (bundle X i ∪ bundle X j) \ C :=
            Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hg, hgC⟩
          have h' := FNAux.case2_core (v i) hvi _ _ hd g hg hmin h1 h2 hh1 hh2 h12 hv1 hv2 _ hD hgD
          rw [hDD, min_comm] at h'
          exact h'
      rcases hcore with h' | h'
      · exact hbase _ h'
      · have h5 : 5 * min (val (v i) C) (val (v i) ((bundle X i ∪ bundle X j) \ C)) ≤
            3 * (val (v i) (bundle X i) + val (v i) ((bundle X j).erase g)) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h5 hβ0.le]
  have hμ : mu2 (v i) (bundle X i ∪ bundle X j) ≤
      3 * (1 + β) * val (v i) (bundle X i) / (5 * β) := by
    unfold mu2
    apply Finset.sup'_le
    intro C hC
    rw [le_div_iff₀ (by positivity)]
    have := hkey C hC
    linarith
  have hpos : 0 ≤ 5 * β / (3 * (1 + β)) := by positivity
  calc 5 * β / (3 * (1 + β)) * mu2 (v i) (bundle X i ∪ bundle X j)
      ≤ 5 * β / (3 * (1 + β)) * (3 * (1 + β) * val (v i) (bundle X i) / (5 * β)) :=
        mul_le_mul_of_nonneg_left hμ hpos
    _ = val (v i) (bundle X i) := by
        have h1 : (1 + β) ≠ 0 := by linarith
        field_simp
