-- Prove2me | solution 1 for Montgomery.exists_fracDecomp_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:42:40.805512+00:00
-- url     : https://prove2.me/submissions/1272d7a6-8927-45f5-8dbf-b4bf381e2c03

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_9a.hex_7c.Thm_Montgomery_eBetween_eq_eBetween
public import Theorems.hex_b0.hex_3b.Thm_Montgomery_oth_ne
public import Theorems.hex_8e.hex_3b.Thm_Montgomery_sum_cliqueBound_le
public import Theorems.hex_1e.hex_a7.Thm_Montgomery_Dense_mono
public import Theorems.hex_08.hex_6f.Thm_Montgomery_SignOK_mono
public import Theorems.hex_90.hex_90.Thm_Montgomery_abs_zPair_sub_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_92.hex_46.Thm_Montgomery_move_to_clique
public import Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset
public import Theorems.hex_bb.hex_f9.Thm_Montgomery_sum_zPair_nbrIn
public import Theorems.hex_c5.hex_7a.Thm_Montgomery_sum_zVert_part
public import Theorems.hex_37.hex_84.Thm_Montgomery_zPair_comm


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 4000000
namespace Montgomery
theorem _root_.solution (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part)
    (hbig : 10 ^ 6 * r ^ 3 ≤ n) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hG := hD.partite
  have h2 : 2 ≤ r := by omega
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = 1 / (10 ^ 6 * (r : ℝ) ^ 3) := ⟨_, rfl⟩
  rw [← hδ_def] at hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ0 : 0 ≤ δ := hD.δ_nonneg
  have hδr : δ * r = 1 / (10 ^ 6 * (r : ℝ) ^ 2) := by
    rw [hδ_def]
    field_simp
  have hδr_small : δ * r ≤ 1 / 900000 := by
    rw [hδr]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ_small : δ ≤ 1 / 2700000 := by
    have : δ * 3 ≤ δ * r := mul_le_mul_of_nonneg_left hr3 hδ0
    linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hbig
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbigR : 10 ^ 6 * (r : ℝ) ^ 3 ≤ n := by exact_mod_cast hbig
  have hk : (0 : ℝ) < k G part univ := by
    exact_mod_cast k_pos hD (by linarith) hn univ
  have hk' : (k G part univ : ℝ) ≠ 0 := hk.ne'
  have hδ8 : δ * (8 * r) ≤ 1 := by nlinarith
  have hn2 : (0 : ℝ) < n ^ 2 := pow_pos hn' 2
  have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := div_nonneg hk.le hn2.le
  -- Lemma 3.3 in the form used below
  have h33 := fun p q (h : G.Adj p q) => abs_zPair_sub_le hD hr hδ8 hn h
  have hz_up : ∀ p q, G.Adj p q →
      (zPair r G p q : ℝ) ≤ (1 + 9 * (δ * r)) * (k G part univ / n ^ 2) := by
    intro p q h
    have := (abs_le.1 (h33 p q h)).2
    nlinarith
  have hz_lo : ∀ p q, G.Adj p q →
      (1 - 9 * (δ * r)) * (k G part univ / n ^ 2) ≤ (zPair r G p q : ℝ) := by
    intro p q h
    have := (abs_le.1 (h33 p q h)).1
    nlinarith
  have hz2 : ∀ x y, G.Adj x y → (zPair r G x y : ℝ) ≤ 2 * (k G part univ / n ^ 2) := by
    intro x y h
    have := hz_up x y h
    nlinarith
  have hv2 : ∀ x, (zVert r G x : ℝ) ≤ 2 * (k G part univ / n) := by
    intro x
    rw [← sum_zPair_nbrIn hG (oth_ne h2 (part x))]
    calc ∑ u ∈ nbrIn G part x (oth h2 (part x)), (zPair r G x u : ℝ)
        ≤ ∑ _u ∈ nbrIn G part x (oth h2 (part x)), 2 * (k G part univ / n ^ 2 : ℝ) :=
          sum_le_sum fun u hu => hz2 x u (by
            simp only [nbrIn, mem_filter, mem_univ, true_and] at hu
            exact hu.1)
      _ = #(nbrIn G part x (oth h2 (part x))) * (2 * (k G part univ / n ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n * (2 * (k G part univ / n ^ 2)) := by
          gcongr
          have := card_le_card (nbrIn_subset (G := G) (part := part) x (oth h2 (part x)))
          rw [hD.card_part] at this
          exact_mod_cast this
      _ = 2 * (k G part univ / n) := by
          field_simp
  -- the edges between two parts
  set i₀ : Fin r := ⟨0, by omega⟩ with hi₀
  set j₀ : Fin r := ⟨1, by omega⟩ with hj₀
  have hij₀ : i₀ ≠ j₀ := by simp [hi₀, hj₀, Fin.ext_iff]
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = eBetween G part i₀ j₀ := ⟨_, rfl⟩
  have hEsum : E = ∑ v ∈ P part i₀, (#(nbrIn G part v j₀) : ℝ) := by
    rw [hE_def, eBetween]
    push_cast
    rfl
  have hE_lo : (1 - δ) * n ^ 2 ≤ E := by
    rw [hEsum]
    calc (1 - δ) * (n : ℝ) ^ 2 = ∑ _v ∈ P part i₀, (1 - δ) * (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul, hD.card_part]
          ring
      _ ≤ _ := sum_le_sum fun v hv => hD.deg v j₀ (by
          have : part v = i₀ := by simpa [P] using hv
          rw [this]
          exact hij₀.symm)
  have hE_up : E ≤ n ^ 2 := by
    rw [hEsum]
    calc ∑ v ∈ P part i₀, (#(nbrIn G part v j₀) : ℝ) ≤ ∑ _v ∈ P part i₀, (n : ℝ) :=
          sum_le_sum fun v _ => by
            have := card_le_card (nbrIn_subset (G := G) (part := part) v j₀)
            rw [hD.card_part] at this
            exact_mod_cast this
      _ = n ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hD.card_part]
          ring
  have hE0 : 0 ≤ E := by nlinarith
  -- the initial weight and the corrections
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = E / k G part univ := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 10 ^ 5 * (r : ℝ) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM_def]; positivity
  have hMδr : M * (δ * r) = 1 / 10 := by
    rw [hM_def, hδr]
    field_simp
  have hMδ : M * δ ≤ 1 / 30 := by
    have : M * δ * r = 1 / 10 := by rw [mul_assoc, hMδr]
    have h3 : M * δ * 3 ≤ M * δ * r :=
      mul_le_mul_of_nonneg_left hr3 (mul_nonneg hM0.le hδ0)
    linarith
  let z : V → V → ℝ := fun p q => M * (c * zPair r G p q - 1)
  let zv : V → ℝ := fun v => M * (c * zVert r G v - #(nbrIn G part v (oth h2 (part v))))
  have hcorr : Corrections G part zv z := by
    refine ⟨fun p q => by simp only [z, zPair_comm], fun p q hpq => ?_, fun v i hi => ?_⟩
    · -- `|c·z_e − 1| ≤ 1/M`
      have hct : c * zPair r G p q = E * zPair r G p q / k G part univ := by
        rw [hc_def]
        ring
      have ht0 : (0 : ℝ) ≤ zPair r G p q := Nat.cast_nonneg _
      have hup : E * zPair r G p q ≤ (1 + 9 * (δ * r)) * k G part univ := by
        have := mul_le_mul hE_up (hz_up p q hpq) ht0 (by positivity)
        calc E * zPair r G p q ≤ n ^ 2 * ((1 + 9 * (δ * r)) * (k G part univ / n ^ 2)) :=
              this
          _ = (1 + 9 * (δ * r)) * k G part univ := by field_simp
      have hlo : (1 - δ) * (1 - 9 * (δ * r)) * k G part univ ≤ E * zPair r G p q := by
        have h9 : 0 ≤ 1 - 9 * (δ * r) := by linarith
        have := mul_le_mul hE_lo (hz_lo p q hpq) (mul_nonneg h9 hA0) hE0
        calc (1 - δ) * (1 - 9 * (δ * r)) * k G part univ
            = (1 - δ) * n ^ 2 * ((1 - 9 * (δ * r)) * (k G part univ / n ^ 2)) := by
              field_simp
          _ ≤ _ := this
      have hu_up : c * zPair r G p q - 1 ≤ 9 * (δ * r) := by
        rw [hct, sub_le_iff_le_add, div_le_iff₀ hk]
        linarith
      have hu_lo : -(δ + 9 * (δ * r)) ≤ c * zPair r G p q - 1 := by
        rw [hct, le_sub_iff_add_le, le_div_iff₀ hk]
        nlinarith [mul_nonneg hδ0 (mul_nonneg hδ0 hr0.le)]
      have a1 := mul_le_mul_of_nonneg_left hu_up hM0.le
      have a2 := mul_le_mul_of_nonneg_left hu_lo hM0.le
      simp only [z]
      rw [abs_le]
      constructor <;> nlinarith [a1, a2, hMδr, hMδ]
    · -- the vertex sums
      simp only [z, zv]
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_zPair_nbrIn hG hi, sum_const,
        nsmul_eq_mul, mul_one, hdiv v i (oth h2 (part v)) hi (oth_ne h2 (part v))]
  have hC : (#(G.cliqueFinset r) : ℝ) = k G part univ := by
    rw [k, cl_univ hG]
  have hzero : ∀ i, ∑ v ∈ P part i, zv v = 0 := by
    intro i
    have h1 : ∑ v ∈ P part i, (#(nbrIn G part v (oth h2 (part v))) : ℝ) = E := by
      rw [hE_def, ← eBetween_eq_eBetween hdiv (oth_ne h2 i).symm hij₀, eBetween]
      push_cast
      refine sum_congr rfl fun v hv => ?_
      have : part v = i := by simpa [P] using hv
      rw [this]
    have h2' : ∑ v ∈ P part i, (zVert r G v : ℝ) = k G part univ := by
      rw [← hC]
      exact_mod_cast sum_zVert_part hG i
    simp only [zv]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, h1, h2', hc_def, div_mul_cancel₀ _ hk', sub_self,
      mul_zero]
  -- Lemma 5.6 for every clique
  have hD16 : Dense G part n (1 / (16 * (r : ℝ) ^ 2)) := by
    refine hD.mono ?_
    rw [hδ_def, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn16 : 16 * r ^ 2 ≤ n := by
    have : 16 * r ^ 2 ≤ 10 ^ 6 * r ^ 3 := by nlinarith
    omega
  have hφ : ∀ K ∈ G.cliqueFinset r, ∃ φ : Finset V → ℝ,
      (∀ p q, G.Adj p q → load r G φ p q = z p q) ∧
        ∀ K' ∈ G.cliqueFinset r, |φ K'| ≤ cliqueBound G part n K K' :=
    fun K hK => move_to_clique hD16 hr hn16 hcorr hzero hK
  choose! φ hφ1 hφ2 using hφ
  -- the decomposition
  refine ⟨fun K' => if K' ∈ G.cliqueFinset r then
      c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ) else 0, fun K' => ?_,
    fun p q hpq => ?_⟩
  · dsimp only
    split_ifs with hK'
    · rw [sub_nonneg, div_le_iff₀ (mul_pos hM0 hk)]
      have hS : ∑ K ∈ G.cliqueFinset r, φ K K' ≤ 31000 * n ^ 2 * r ^ 2 :=
        calc ∑ K ∈ G.cliqueFinset r, φ K K' ≤ ∑ K ∈ G.cliqueFinset r, |φ K K'| :=
              sum_le_sum fun K _ => le_abs_self _
          _ ≤ ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K' :=
              sum_le_sum fun K hK => hφ2 K hK K' hK'
          _ ≤ _ := sum_cliqueBound_le hG hn hk hz2 hv2 hK'
      have hcMk : c * (M * k G part univ) = M * E := by
        rw [hc_def]
        field_simp
      rw [hcMk]
      have hME := mul_le_mul_of_nonneg_left hE_lo hM0.le
      have hMr : M * ((1 - δ) * n ^ 2) ≥ 31000 * n ^ 2 * r ^ 2 := by
        rw [hM_def]
        have : (1 - δ) ≥ 4 / 5 := by linarith
        nlinarith [pow_nonneg hn'.le 2, pow_nonneg hr0.le 2,
          mul_nonneg (pow_nonneg hn'.le 2) (pow_nonneg hr0.le 2)]
      linarith
    · exact le_rfl
  · unfold load
    have e1 : ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K',
        (if K' ∈ G.cliqueFinset r then
          c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ) else 0) =
        ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K',
          (c - (∑ K ∈ G.cliqueFinset r, φ K K') / (M * k G part univ)) :=
      sum_congr rfl fun K' hK' => if_pos (mem_filter.1 hK').1
    have e2 : ∑ K' ∈ G.cliqueFinset r with p ∈ K' ∧ q ∈ K', ∑ K ∈ G.cliqueFinset r, φ K K' =
        k G part univ * z p q := by
      rw [sum_comm, ← hC, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun K hK => hφ1 K hK p q hpq
    rw [e1, sum_sub_distrib, sum_const, ← sum_div, e2]
    simp only [z, nsmul_eq_mul]
    change (zPair r G p q : ℝ) * c - _ = 1
    field_simp
    ring
end Montgomery
