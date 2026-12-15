-- Prove2me | solution 1 for DupuisDecoupling.Locking.lemma_I_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:40:00.511484+00:00
-- url     : https://prove2.me/submissions/6cf97a59-c56a-4870-ab5c-df3196ae9f32

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix

set_option autoImplicit false

namespace LockI11

open MeasureTheory Metric
open scoped NNReal ENNReal ComplexOrder
open Set

section
open scoped MatrixOrder
theorem traceNorm_le_rank {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    WildeQIT.traceNorm M ≤ Real.sqrt (M.rank * (Matrix.trace (Mᴴ * M)).re) := by
  have hQ : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hQ.isHermitian
  have h0 : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.mpr hQ
  have hs : CFC.sqrt (Mᴴ * M) = hH.cfc Real.sqrt := by
    rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, Matrix.IsHermitian.cfc_eq]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hQ.eigenvalues_nonneg
  have htr : (Matrix.trace (CFC.sqrt (Mᴴ * M))).re = ∑ i, Real.sqrt (hH.eigenvalues i) := by
    rw [hs]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal]
  have htr2 : (Matrix.trace (Mᴴ * M)).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  have hrank : (Mᴴ * M).rank = M.rank := Matrix.rank_conjTranspose_mul_self M
  have hr := hH.rank_eq_card_non_zero_eigs
  unfold WildeQIT.traceNorm
  rw [htr]
  rw [htr2, ← hrank, hr]
  set s : Finset n := Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0) with hsdef
  have hcard : (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) = s.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have h1 : ∑ i, Real.sqrt (hH.eigenvalues i) = ∑ i ∈ s, Real.sqrt (hH.eigenvalues i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  have h2 : ∑ i, hH.eigenvalues i = ∑ i ∈ s, hH.eigenvalues i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  rw [h1, h2]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => Real.sqrt (hH.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  calc _ ≤ _ := this
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sq_sqrt (hnn i)]

end
lemma sq_diff_rank_one {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ∑ a, ∑ a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      (∑ a, ‖u a‖ ^ 2) ^ 2 + (∑ a, ‖v a‖ ^ 2) ^ 2 - 2 * ‖∑ a, star (u a) * v a‖ ^ 2 := by
  have h1 : ∀ a a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      ‖u a‖ ^ 2 * ‖u a'‖ ^ 2 + ‖v a‖ ^ 2 * ‖v a'‖ ^ 2
        - 2 * ((u a * star (v a)) * (star (u a') * v a')).re := by
    intro a a'
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_sub]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.normSq_mul, Complex.normSq_conj]
    have : u a * (starRingEnd ℂ) (u a') * ((starRingEnd ℂ) (v a) * v a') =
        u a * (starRingEnd ℂ) (v a) * ((starRingEnd ℂ) (u a') * v a') := by ring
    rw [this]
  simp_rw [h1]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
      = ‖∑ a, star (u a) * v a‖ ^ 2 := by
    have : ∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)
        = (∑ a, u a * star (v a)) * (∑ a, star (u a) * v a) := by
      rw [Finset.sum_mul_sum]
    have h3 : (∑ a, u a * star (v a)) = star (∑ a, star (u a) * v a) := by
      simp [star_sum]
    have h4 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
        = (∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)).re := by
      simp [Complex.re_sum]
    rw [h4, this, h3, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [h2]
  ring


lemma trace_re_eq {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] (M : Matrix p q ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast



theorem finset_card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (t : Finset E) (ht : ∀ x ∈ t, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y) :
    (t.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E := by
  set D := Module.finrank ℝ E
  let μ : Measure E := Measure.addHaar
  have hm0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hmtop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (↑t : Set E).PairwiseDisjoint (fun x => ball x (ε / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hsep x hx y hy hxy
    rw [mem_ball] at hzx hzy
    have := dist_triangle x z y
    rw [dist_comm z x] at hzx
    linarith
  have hsub : (⋃ x ∈ t, ball x (ε / 2)) ⊆ ball 0 (1 + ε / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hzx
    have := norm_le_norm_add_norm_sub' z x
    have := ht x hx
    have h3 : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
    linarith
  have hunion : μ (⋃ x ∈ t, ball x (ε / 2)) =
      (t.card : ℝ≥0∞) * (ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
    simp_rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < ε / 2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hbig : μ (ball 0 (1 + ε / 2)) = ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) :=
    Measure.addHaar_ball_of_pos μ _ (by positivity)
  have hle : (t.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) := by
    rw [mul_assoc, ← hunion, ← hbig]
    exact measure_mono hsub
  rw [mul_comm _ (μ (ball 0 1)), mul_comm _ (μ (ball 0 1)),
    ENNReal.mul_le_mul_iff_right hm0 hmtop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpos : (0:ℝ) < (ε / 2) ^ D := by positivity
  rw [← le_div_iff₀ hpos] at hle
  calc (t.card : ℝ) ≤ (1 + ε / 2) ^ D / (ε / 2) ^ D := hle
    _ = ((1 + ε / 2) / (ε / 2)) ^ D := by rw [← div_pow]
    _ = (1 + 2 / ε) ^ D := by
        congr 1
        field_simp
        ring


theorem encard_le_of_separated' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (C : Set E) (hC : ∀ x ∈ C, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε < dist x y) :
    C.encard ≤ (Nat.floor ((1 + 2 / ε) ^ Module.finrank ℝ E) : ℕ∞) := by
  set D := Module.finrank ℝ E
  have key : ∀ t : Finset E, ↑t ⊆ C → (t.card : ℝ) ≤ (1 + 2 / ε) ^ D := fun t hts =>
    finset_card_le_of_separated ε hε t (fun x hx => hC x (hts hx))
      (fun x hx y hy hxy => hsep x (hts hx) y (hts hy) hxy)
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := (Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor ((1 + 2 / ε) ^ D) + 1))
    have h1 := key t hts
    rw [htc] at h1
    have h2 := Nat.lt_floor_add_one ((1 + 2 / ε) ^ D)
    push_cast at h1
    linarith
  rw [hfin.encard_eq_coe_toFinset_card]
  have := key hfin.toFinset (by simp)
  exact_mod_cast Nat.le_floor this


open DupuisDecoupling.Decoupling DupuisDecoupling.Locking

lemma proj_sub_rank {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ) :
    (proj ψ - proj φ).rank ≤ 2 := by
  set X : Matrix A (Fin 2) ℂ := Matrix.of fun a i => ![ψ a, φ a] i
  set Y : Matrix (Fin 2) A ℂ := Matrix.of fun i b => ![star (ψ b), -star (φ b)] i
  have hD : proj ψ - proj φ = X * Y := by
    ext a b
    simp [X, Y, proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hD]
  calc (X * Y).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp

lemma vecNorm_sq {A : Type} [Fintype A] (ψ : A → ℂ) :
    vecNorm ψ ^ 2 = ∑ i, Complex.normSq (ψ i) := by
  unfold vecNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

lemma key {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ) (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) (t : ℝ) (ht : vecNorm (ψ - φ) ≤ t) :
    WildeQIT.traceNorm (proj ψ - proj φ) ≤ 2 * t := by
  have hb := traceNorm_le_rank (proj ψ - proj φ)
  have hr := proj_sub_rank ψ φ
  set c : ℂ := ∑ a, star (ψ a) * φ a with hc
  have htr : (Matrix.trace ((proj ψ - proj φ)ᴴ * (proj ψ - proj φ))).re = 2 - 2 * ‖c‖ ^ 2 := by
    rw [trace_re_eq]
    have : ∀ a b, (proj ψ - proj φ) a b = ψ a * star (ψ b) - φ a * star (φ b) := by
      intro a b; simp [proj, Matrix.vecMulVec_apply]
    simp_rw [this]
    rw [sq_diff_rank_one]
    have e1 : ∑ a, ‖ψ a‖ ^ 2 = 1 := by simp_rw [Complex.sq_norm]; exact hψ
    have e2 : ∑ a, ‖φ a‖ ^ 2 = 1 := by simp_rw [Complex.sq_norm]; exact hφ
    rw [e1, e2]; ring
  have hn : vecNorm (ψ - φ) ^ 2 = 2 - 2 * c.re := by
    rw [vecNorm_sq]
    simp only [Pi.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i, Complex.normSq (ψ i) = 1 := hψ
    have h2 : ∑ i, Complex.normSq (φ i) = 1 := hφ
    rw [h1, h2, ← Finset.mul_sum]
    have : ∑ i, (ψ i * (starRingEnd ℂ) (φ i)).re = c.re := by
      rw [hc, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.conj_re]
      simp [Complex.star_def, mul_comm]
    rw [this]; ring
  have hnn : 0 ≤ vecNorm (ψ - φ) := Real.sqrt_nonneg _
  have hre1 : c.re ≤ 1 := by nlinarith
  have hcs : c.re ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, sq]; exact Complex.re_sq_le_normSq c
  have hrk : ((proj ψ - proj φ).rank : ℝ) ≤ 2 := by exact_mod_cast hr
  have hT : 0 ≤ 2 - 2 * ‖c‖ ^ 2 := by
    rw [← htr, trace_re_eq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [htr] at hb
  refine hb.trans ?_
  have ht0 : 0 ≤ t := hnn.trans ht
  rw [show 2 * t = Real.sqrt ((2 * t) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have hsq : vecNorm (ψ - φ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hnn ht 2
  have hrk0 : (0:ℝ) ≤ (proj ψ - proj φ).rank := by positivity
  calc ((proj ψ - proj φ).rank : ℝ) * (2 - 2 * ‖c‖ ^ 2) ≤ 2 * (2 - 2 * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hrk hT
    _ ≤ (2 * t) ^ 2 := by nlinarith

end LockI11

open LockI11 DupuisDecoupling.Locking DupuisDecoupling.Decoupling Metric
open scoped NNReal ENNReal

lemma euc_norm_eq {A : Type} [Fintype A] (x : EuclideanSpace ℂ A) :
    ‖x‖ = vecNorm (fun i => x i) := by
  rw [EuclideanSpace.norm_eq]; unfold vecNorm; simp_rw [Complex.sq_norm]

theorem solution {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ)
    (hε : (0 < ε ∧ ε ≤ 1) ∨ (4 ≤ ε ∧ ε ≤ 5)) :
    ∃ 𝔑 : Finset (A → ℂ), IsEpsNet ε (𝔑 : Set (A → ℂ)) ∧
      (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by
  rcases hε with ⟨hε0, hε1⟩ | ⟨hε4, hε5⟩
  · -- small ε: maximal separated set on the unit sphere
    let E := EuclideanSpace ℂ A
    let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hδ : (δ : ℝ) = ε / 2 := rfl
    let S : Set E := sphere 0 1
    have hD : Module.finrank ℝ E = 2 * Fintype.card A := by
      rw [finrank_real_of_complex, finrank_euclideanSpace]
    have hsepd : ∀ C : Set E, IsSeparated (δ : ℝ≥0∞) C → ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ε / 2 < dist x y := by
      intro C hC x hx y hy hxy
      have : (δ : ℝ≥0∞) < edist x y := hC hx hy hxy
      rw [edist_dist] at this
      rw [← hδ]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.2).mp (by simpa using this)
    have hpack : packingNumber δ S ≤ (Nat.floor ((1 + 2 / (ε / 2)) ^ Module.finrank ℝ E) : ℕ∞) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro C hCS hC
      apply encard_le_of_separated' (ε / 2) (by positivity) C
      · intro x hx
        have := hCS hx
        simp [S] at this
        exact this.le
      · exact hsepd C hC
    have htop : packingNumber δ S ≠ ⊤ := by
      intro h; rw [h] at hpack; simp at hpack
    set Cs := maximalSeparatedSet δ S with hCs
    have hfin : Cs.Finite := by
      rw [← Set.encard_ne_top_iff, hCs, encard_maximalSeparatedSet htop]; exact htop
    have hcov := isCover_maximalSeparatedSet htop
    have hsub : Cs ⊆ S := maximalSeparatedSet_subset
    have hsep : IsSeparated (δ : ℝ≥0∞) Cs := isSeparated_maximalSeparatedSet
    refine ⟨hfin.toFinset.image (fun x : E => fun i => x i), ⟨?_, ?_⟩, ?_⟩
    · intro φ hφ
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset] at hφ
      obtain ⟨x, hx, rfl⟩ := hφ
      have h1 : ‖x‖ = 1 := by simpa [S] using hsub hx
      rw [euc_norm_eq] at h1
      have h2 := vecNorm_sq (fun i => x i)
      rw [h1] at h2
      unfold IsUnitVec; linarith
    · intro ψ hψ
      let x : E := WithLp.toLp 2 ψ
      have hxS : x ∈ S := by
        have : ‖x‖ = 1 := by
          rw [euc_norm_eq]; unfold vecNorm
          have : (∑ i, Complex.normSq (x i)) = 1 := hψ
          rw [this, Real.sqrt_one]
        simpa [S] using this
      obtain ⟨y, hy, hxy⟩ := hcov hxS
      have hd : dist x y ≤ ε / 2 := by
        have : edist x y ≤ (δ : ℝ≥0∞) := hxy
        rw [edist_dist] at this
        rw [← hδ]
        exact (ENNReal.ofReal_le_ofReal_iff δ.2).mp (by simpa using this)
      have hv : vecNorm (ψ - fun i => y i) ≤ ε / 2 := by
        rw [dist_eq_norm, euc_norm_eq] at hd
        exact hd
      have hyu : IsUnitVec (fun i => y i) := by
        have h1 : ‖y‖ = 1 := by simpa [S] using hsub hy
        rw [euc_norm_eq] at h1
        have h2 := vecNorm_sq (fun i => y i)
        rw [h1] at h2
        unfold IsUnitVec; linarith
      refine ⟨fun i => y i, ?_, hv, ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨y, hy, rfl⟩
      · have := key ψ (fun i => y i) hψ hyu (ε / 2) hv
        linarith
    · calc ((hfin.toFinset.image (fun x : E => fun i => x i)).card : ℝ)
          ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ (1 + 2 / (ε / 2)) ^ Module.finrank ℝ E := by
          apply finset_card_le_of_separated (ε / 2) (by positivity)
          · intro x hx
            have := hsub (by simpa using hx)
            simp [S] at this
            exact this.le
          · intro x hx y hy hxy
            exact hsepd Cs hsep x (by simpa using hx) y (by simpa using hy) hxy
        _ ≤ (5 / ε) ^ (2 * Fintype.card A) := by
          rw [hD]
          apply pow_le_pow_left₀ (by positivity)
          have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
          have e1 : (2:ℝ) / (ε / 2) = 4 * (1 / ε) := by field_simp; ring
          have e2 : (5:ℝ) / ε = 5 * (1 / ε) := by ring
          rw [e1, e2]; linarith
  · have hε0 : 0 < ε := by linarith
    have hpow : (1:ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by
      apply one_le_pow₀
      rw [le_div_iff₀ hε0]; linarith
    by_cases hA : Nonempty A
    · obtain ⟨a⟩ := hA
      let e : A → ℂ := Pi.single a 1
      have heu : IsUnitVec e := by
        unfold IsUnitVec
        rw [Finset.sum_eq_single a]
        · simp [e]
        · intro b _ hb; simp [e, hb]
        · simp
      refine ⟨{e}, ⟨?_, ?_⟩, ?_⟩
      · intro φ hφ
        simp at hφ; rw [hφ]; exact heu
      · intro ψ hψ
        have hv : vecNorm (ψ - e) ≤ 2 := by
          have h := norm_sub_le (WithLp.toLp 2 ψ : EuclideanSpace ℂ A) (WithLp.toLp 2 e)
          rw [euc_norm_eq, euc_norm_eq, euc_norm_eq] at h
          have hu : ∀ f : A → ℂ, IsUnitVec f → vecNorm f = 1 := by
            intro f hf; unfold vecNorm; rw [hf, Real.sqrt_one]
          have h1 := hu ψ hψ
          have h2 := hu e heu
          simp only [PiLp.sub_apply, PiLp.toLp_apply] at h
          have h3 : vecNorm (ψ - e) = vecNorm (fun i => ψ i - e i) := rfl
          rw [h3]
          have h1' : vecNorm (fun i => ψ i) = 1 := h1
          have h2' : vecNorm (fun i => e i) = 1 := h2
          linarith
        refine ⟨e, by simp, by linarith, ?_⟩
        have := key ψ e hψ heu 2 hv
        linarith
      · simpa using hpow
    · refine ⟨∅, ⟨by simp, ?_⟩, by simp; linarith⟩
      intro ψ hψ
      exfalso
      haveI : IsEmpty A := not_nonempty_iff.mp hA
      unfold IsUnitVec at hψ
      simp at hψ
