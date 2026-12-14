-- Prove2me | solution 1 for NoisyStorageOT.protocol1_security
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:29:10.706625+00:00
-- url     : https://prove2.me/submissions/4e1040be-0d9c-4237-ab5d-3d45e328bf28

import Theorems.hex_8f.hex_06.Thm_NoisyStorageOT_lemma_4
import Theorems.hex_1a.hex_e5.Thm_NoisyStorageOT_uncertainty_product
import Theorems.hex_1a.hex_c6.Thm_NoisyStorageOT_sec_chain


open Matrix NoisyStorageOT
open scoped ComplexOrder

private theorem bb_data (z : Bool) (b : Basis) :
    (bb84 z b)ᴴ = bb84 z b ∧ bb84 z b * bb84 z b = bb84 z b ∧ (bb84 z b).trace = 1 := by
  cases z <;> cases b <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [bb84, Matrix.mul_apply, Fin.sum_univ_two])
    | norm_num [bb84, Matrix.trace, Fin.sum_univ_two]

private theorem pg_range {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) (b : Basis) :
    1/2 ≤ PgBasis S.apply b ∧ PgBasis S.apply b ≤ 1 := by
  classical
  let ρ := fun z => S.apply (bb84 z b)
  have ht (z : Bool) : (ρ z).trace = 1 := by
    simp only [ρ, WildeQIT.QChannel.apply, Matrix.trace_sum, Matrix.trace_mul_cycle (S.K _) (bb84 z b)]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, S.complete, one_mul, (bb_data z b).2.2]
  have hn (z : Bool) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
      0 ≤ (M * ρ z).trace.re := by
    dsimp only [ρ]
    rw [WildeQIT.QChannel.apply, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_nonneg
    intro j _
    let A := S.K j * bb84 z b
    have he : S.K j * bb84 z b * (S.K j)ᴴ = A * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, (bb_data z b).1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bb84 z b), (bb_data z b).2.1]
    rw [he, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact (RCLike.nonneg_iff.mp (hM.conjTranspose_mul_mul_same A).trace_nonneg).1
  let T := fun M : Bool → Matrix (Fin k) (Fin k) ℂ =>
    ∑ z, (M z * ((1/2 : ℂ) • ρ z)).trace.re
  have hub (M : Bool → Matrix (Fin k) (Fin k) ℂ) (hM : IsPOVM M) : T M ≤ 1 := by
    have hsum := hM.2
    rw [Fintype.sum_bool] at hsum
    have h (z : Bool) : (M z * ρ z).trace.re ≤ 1 := by
      have eqn := congrArg (fun A : Matrix (Fin k) (Fin k) ℂ => (A * ρ z).trace.re) hsum
      simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, one_mul, ht, Complex.one_re] at eqn
      cases z <;> linarith [hn false (M true) (hM.1 _), hn true (M false) (hM.1 _)]
    simp [T, Matrix.trace_smul, Complex.mul_re] 
    linarith [h true, h false]
  let M0 := fun z : Bool => if z then (1 : Matrix (Fin k) (Fin k) ℂ) else 0
  have hp : IsPOVM M0 := by
    refine ⟨fun z => ?_, ?_⟩
    · cases z <;> simp [M0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
    · simp [M0]
  have hw : T M0 = 1/2 := by simp [T,M0, Matrix.trace_smul, ht]
  change 1/2 ≤ sSup {p | ∃ M, IsPOVM M ∧ p = T M} ∧ _ ≤ 1
  have mem : (1/2 : ℝ) ∈ {p | ∃ M, IsPOVM M ∧ p = T M} := ⟨M0,hp,hw.symm⟩
  have ub : (1:ℝ) ∈ upperBounds {p | ∃ M, IsPOVM M ∧ p = T M} := by
    rintro p ⟨M,hM,rfl⟩; exact hub M hM
  exact ⟨le_csSup ⟨1,ub⟩ mem,csSup_le ⟨_,mem⟩ ub⟩

private theorem delta_nonneg {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) : 0 ≤ Delta S :=
  Real.sqrt_nonneg _

private theorem average_bound {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    Real.sqrt ((1/2^n : ℝ) * ∏ i, (1 + PgBasis (S i).apply (choiceC' S).other)) ≤
      DeltaMax S ^ (Real.logb 2 (4/3)/2 * (n:ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : 0 ≤ DeltaMax S := (delta_nonneg (S (Classical.arbitrary _))).trans
    (le_ciSup (Finite.bddAbove_range (fun i => Delta (S i))) _)
  have hu := uncertainty_product hn S
  have h := lemma_4 n (DeltaMax S) hp _ (fun i => pg_range (S i) _) (hu.1.trans hu.2)
  calc
    _ ≤ Real.sqrt (DeltaMax S ^ (Real.logb 2 (4/3)*(n:ℝ))) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp]; congr 1; ring

theorem solution :
    (∀ (n ℓ : ℕ), 1 ≤ n → ∀ (𝓕 : Finset (Hash n ℓ)), IsTwoUniversal 𝓕 →
      ∀ (d : Fin n → ℕ) (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))),
        deltaSec 𝓕 S ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) *
          DeltaMax S ^ (Real.logb 2 (4 / 3) / 2 * (n : ℝ))) ∧
    (∀ Δ₀ : ℝ, Δ₀ < 1 → ∀ ℓ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (𝓕 : Finset (Hash n ℓ)), IsTwoUniversal 𝓕 →
      ∀ (d : Fin n → ℕ) (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))),
        (∀ i, Delta (S i) ≤ Δ₀) → deltaSec 𝓕 S < ε) := by
  have finiteBound (n ℓ : ℕ) (hn : 1 ≤ n) (𝓕 : Finset (Hash n ℓ)) (h𝓕 : IsTwoUniversal 𝓕)
      (d : Fin n → ℕ) (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
      deltaSec 𝓕 S ≤ (2 : ℝ)^((ℓ : ℝ)/2-1) * DeltaMax S^(Real.logb 2 (4/3)/2*(n:ℝ)) := by
    obtain ⟨_, h, h', e⟩ := sec_chain 𝓕 h𝓕 S
    exact (h.trans (h'.trans e.le)).trans (mul_le_mul_of_nonneg_left (average_bound hn S) (by positivity))
  refine ⟨finiteBound, ?_⟩
  intro D hD ℓ ε hε
  let p := max 0 D
  have hp : 0 ≤ p := le_max_left _ _
  have hp1 : p < 1 := max_lt (by norm_num) hD
  let a : ℝ := Real.logb 2 (4/3)/2
  have ha : 0 < a := div_pos (Real.logb_pos (by norm_num) (by norm_num)) (by norm_num)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp a)
    (Real.rpow_lt_one hp hp1 ha)).const_mul ((2:ℝ)^((ℓ:ℝ)/2-1))
  rw [mul_zero] at hlim
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨max 1 N, fun n hn 𝓕 h𝓕 d S hS => ?_⟩
  have h1 := (le_max_left 1 N).trans hn
  have : Nonempty (Fin n) := ⟨⟨0,h1⟩⟩
  have hnn : 0 ≤ DeltaMax S := (delta_nonneg (S (Classical.arbitrary _))).trans
    (le_ciSup (Finite.bddAbove_range (fun i => Delta (S i))) _)
  have hmax : DeltaMax S ≤ p := ciSup_le fun i => (hS i).trans (le_max_right _ _)
  apply lt_of_le_of_lt (finiteBound n ℓ h1 𝓕 h𝓕 d S)
  apply lt_of_le_of_lt _ (hN n ((le_max_right _ _).trans hn))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast (p^a), ← Real.rpow_mul hp]
  exact Real.rpow_le_rpow hnn hmax (mul_nonneg ha.le (Nat.cast_nonneg n))

