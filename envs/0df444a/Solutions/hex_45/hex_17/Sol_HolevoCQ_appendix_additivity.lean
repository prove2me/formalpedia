-- Prove2me | solution 1 for HolevoCQ.appendix_additivity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:19:12.52064+00:00
-- url     : https://prove2.me/submissions/2f39cacf-9a14-4316-9034-62264e9bfdb7

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_3e.hex_2c.Def_HolevoCQ_holevoChi
import Theorems.hex_4f.hex_b1.Thm_QAlgorithms_Arunachalam_vnEntropy_subadditive
import Theorems.hex_22.hex_c2.Thm_HarlowTASI_vonNeumannEntropy_kronecker

open QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder

private lemma trace_cfc_isHermitian {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (cfc f ρ).trace = ∑ i, (f (hρ.eigenvalues i) : ℂ) := by
  rw [hρ.cfc_eq f]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  have hUU : (star (hρ.eigenvectorUnitary : Matrix D D ℂ)) *
      (hρ.eigenvectorUnitary : Matrix D D ℂ) = 1 :=
    Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

private lemma vnEntropy_eq_harlow_div_log2 {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) :
    vnEntropy ρ = HarlowTASI.vonNeumannEntropy ρ / Real.log 2 := by
  unfold vnEntropy HarlowTASI.vonNeumannEntropy
  rw [dif_pos hρ, trace_cfc_isHermitian hρ, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.negMulLog, Real.logb]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vnEntropy_kronecker_density {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] {A : Matrix D₁ D₁ ℂ} {B : Matrix D₂ D₂ ℂ}
    (hA : QAlgorithms.IsDensityMatrix A) (hB : QAlgorithms.IsDensityMatrix B) :
    vnEntropy (A ⊗ₖ B) = vnEntropy A + vnEntropy B := by
  have hAh : A.IsHermitian := hA.1.isHermitian
  have hBh : B.IsHermitian := hB.1.isHermitian
  have hABh : (A ⊗ₖ B).IsHermitian := (hA.1.kronecker hB.1).isHermitian
  rw [vnEntropy_eq_harlow_div_log2 hABh, vnEntropy_eq_harlow_div_log2 hAh,
      vnEntropy_eq_harlow_div_log2 hBh]
  rw [HarlowTASI.vonNeumannEntropy_kronecker A B hAh hBh, hA.2, hB.2]
  simp [add_div]

private lemma vnEntropy_nonneg_of_density {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ := by
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  unfold vnEntropy
  rw [trace_cfc_isHermitian hρh, Complex.re_sum]
  simp only [Complex.ofReal_re, ← Finset.sum_neg_distrib]
  have htr : ∑ i, hρh.eigenvalues i = 1 := by
    have h1 : (cfc (fun x : ℝ => x) ρ).trace = ∑ i, (hρh.eigenvalues i : ℂ) :=
      trace_cfc_isHermitian hρh (fun x => x)
    rw [cfc_id' ℝ ρ, hρ.2] at h1
    have h2 : ((∑ i, hρh.eigenvalues i : ℝ) : ℂ) = 1 := by
      simpa using h1.symm
    exact_mod_cast h2
  have hnn : ∀ i, 0 ≤ hρh.eigenvalues i := hρ.1.eigenvalues_nonneg
  refine Finset.sum_nonneg fun i _ => ?_
  have hle1 : hρh.eigenvalues i ≤ 1 := by
    calc hρh.eigenvalues i
        ≤ ∑ j, hρh.eigenvalues j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      _ = 1 := htr
  have hlog : Real.logb 2 (hρh.eigenvalues i) ≤ 0 := by
    by_cases hz : hρh.eigenvalues i = 0
    · simp [hz]
    · exact Real.logb_nonpos (by norm_num) (hnn i) hle1
  nlinarith [hnn i, hlog]

private lemma vnEntropy_le_card_div_log2 {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) :
    vnEntropy ρ ≤ (Fintype.card D : ℝ) / Real.log 2 := by
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vnEntropy_eq_harlow_div_log2 hρh]
  unfold HarlowTASI.vonNeumannEntropy
  rw [dif_pos hρh]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  calc ∑ i, Real.negMulLog (hρh.eigenvalues i)
      ≤ ∑ _i : D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hx0 : 0 ≤ hρh.eigenvalues i := hρ.1.eigenvalues_nonneg i
        unfold Real.negMulLog
        by_cases hz : hρh.eigenvalues i = 0
        · simp [hz]
        · have hxpos : 0 < hρh.eigenvalues i := lt_of_le_of_ne hx0 (Ne.symm hz)
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          rw [Real.log_inv] at hinv
          have hmul := mul_le_mul_of_nonneg_left hinv hx0
          rw [mul_sub, mul_inv_cancel₀ hz, mul_one] at hmul
          linarith
    _ = (Fintype.card D : ℝ) := by simp

private lemma isDensityMatrix_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, QAlgorithms.IsDensityMatrix (S i))
    (π : A → ℝ) (hπ : π ∈ stdSimplex ℝ A) :
    QAlgorithms.IsDensityMatrix (avgState S π) := by
  constructor
  · classical
    unfold avgState
    induction (Finset.univ : Finset A) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ.1 a
      exact ((hS a).1.smul h0).add ih
  · unfold avgState
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, (fun i => (hS i).2), mul_one, ← Complex.ofReal_sum]
    exact_mod_cast hπ.2

private lemma bddAbove_holevoChi {A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, QAlgorithms.IsDensityMatrix (S i)) :
    BddAbove (Set.range fun π : stdSimplex ℝ A => holevoChi S π) := by
  refine ⟨(Fintype.card D : ℝ) / Real.log 2, ?_⟩
  rintro _ ⟨⟨π, hπ⟩, rfl⟩
  change holevoChi S π ≤ (Fintype.card D : ℝ) / Real.log 2
  unfold holevoChi
  have h1 : vnEntropy (avgState S π) ≤ (Fintype.card D : ℝ) / Real.log 2 :=
    vnEntropy_le_card_div_log2 (isDensityMatrix_avgState S hS π hπ)
  have h2 : 0 ≤ ∑ i, π i * vnEntropy (S i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ.1 i) (vnEntropy_nonneg_of_density (hS i))
  linarith

private lemma nonempty_stdSimplex {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] :
    Nonempty (stdSimplex ℝ A) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨⟨fun a => if a = a₀ then 1 else 0, ?_, ?_⟩⟩
  · intro a; dsimp only; split_ifs <;> norm_num
  · simp

theorem solution {A₁ A₂ D₁ D₂ : Type} [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂] [Fintype D₁] [DecidableEq D₁] [Fintype D₂]
    [DecidableEq D₂] (S₁ : A₁ → Matrix D₁ D₁ ℂ) (S₂ : A₂ → Matrix D₂ D₂ ℂ)
    (hS₁ : ∀ i, IsDensityMatrix (S₁ i)) (hS₂ : ∀ j, IsDensityMatrix (S₂ j)) :
    (⨆ π : stdSimplex ℝ (A₁ × A₂), holevoChi (fun ij : A₁ × A₂ => S₁ ij.1 ⊗ₖ S₂ ij.2) π) =
      (⨆ π : stdSimplex ℝ A₁, holevoChi S₁ π) + (⨆ π : stdSimplex ℝ A₂, holevoChi S₂ π) := by
  set S₁₂ : A₁ × A₂ → Matrix (D₁ × D₂) (D₁ × D₂) ℂ := fun ij => S₁ ij.1 ⊗ₖ S₂ ij.2
  have hS₁₂ : ∀ ij, IsDensityMatrix (S₁₂ ij) := fun ij =>
    ⟨(hS₁ ij.1).1.kronecker (hS₂ ij.2).1, by
      simp [S₁₂, Matrix.trace_kronecker, (hS₁ ij.1).2, (hS₂ ij.2).2]⟩
  have : Nonempty (stdSimplex ℝ A₁) := nonempty_stdSimplex
  have : Nonempty (stdSimplex ℝ A₂) := nonempty_stdSimplex
  have : Nonempty (stdSimplex ℝ (A₁ × A₂)) := nonempty_stdSimplex
  have hbdd₁ := bddAbove_holevoChi S₁ hS₁
  have hbdd₂ := bddAbove_holevoChi S₂ hS₂
  have hbdd₁₂ := bddAbove_holevoChi S₁₂ hS₁₂
  apply le_antisymm
  · refine ciSup_le fun ⟨π, hπ⟩ => ?_
    change holevoChi S₁₂ π ≤ _
    let π₁ : A₁ → ℝ := fun i => ∑ j, π (i, j)
    let π₂ : A₂ → ℝ := fun j => ∑ i, π (i, j)
    have hπ₁ : π₁ ∈ stdSimplex ℝ A₁ :=
      ⟨fun i => Finset.sum_nonneg fun j _ => hπ.1 (i, j), by
        simpa [π₁, Fintype.sum_prod_type] using hπ.2⟩
    have hπ₂ : π₂ ∈ stdSimplex ℝ A₂ :=
      ⟨fun j => Finset.sum_nonneg fun i _ => hπ.1 (i, j), by
        simpa [π₂, Fintype.sum_prod_type_right] using hπ.2⟩
    have hρ₁₂ : IsDensityMatrix (avgState S₁₂ π) := isDensityMatrix_avgState S₁₂ hS₁₂ π hπ
    have htrR : traceRight (avgState S₁₂ π) = avgState S₁ π₁ := by
      ext d d'
      simp only [traceRight, avgState, S₁₂, π₁, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type,
        Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ j, ∑ h, ((π (i, j) : ℝ) : ℂ) * (S₁ i d d' * S₂ j h h) =
          ((π (i, j) : ℝ) : ℂ) * S₁ i d d' := fun j => by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have : ∑ h, S₂ j h h = 1 := (hS₂ j).2
        rw [this, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_mul]
    have htrL : traceLeft (avgState S₁₂ π) = avgState S₂ π₂ := by
      ext d d'
      simp only [traceLeft, avgState, S₁₂, π₂, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type_right,
        Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ i, ∑ h, ((π (i, j) : ℝ) : ℂ) * (S₁ i h h * S₂ j d d') =
          ((π (i, j) : ℝ) : ℂ) * S₂ j d d' := fun i => by
        have : ∀ h, ((π (i, j) : ℝ) : ℂ) * (S₁ i h h * S₂ j d d') =
            (((π (i, j) : ℝ) : ℂ) * S₂ j d d') * S₁ i h h := fun h => by ring
        simp_rw [this, ← Finset.mul_sum]
        have h1 : ∑ h, S₁ i h h = 1 := (hS₁ i).2
        rw [h1, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_mul]
    have hsub : vnEntropy (avgState S₁₂ π) ≤ vnEntropy (avgState S₁ π₁) + vnEntropy (avgState S₂ π₂) := by
      have h := QAlgorithms.Arunachalam.vnEntropy_subadditive (avgState S₁₂ π) hρ₁₂
      rwa [htrR, htrL] at h
    have hsum : ∑ ij : A₁ × A₂, π ij * vnEntropy (S₁₂ ij) =
        (∑ i, π₁ i * vnEntropy (S₁ i)) + (∑ j, π₂ j * vnEntropy (S₂ j)) := by
      have hstep : ∀ ij : A₁ × A₂, π ij * vnEntropy (S₁₂ ij) =
          π ij * vnEntropy (S₁ ij.1) + π ij * vnEntropy (S₂ ij.2) := fun ij => by
        rw [vnEntropy_kronecker_density (hS₁ ij.1) (hS₂ ij.2), mul_add]
      simp_rw [hstep, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [π₁, Finset.sum_mul]
      · rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [π₂, Finset.sum_mul]
    have hchi : holevoChi S₁₂ π ≤ holevoChi S₁ π₁ + holevoChi S₂ π₂ := by
      unfold holevoChi
      linarith
    have hle1 : holevoChi S₁ π₁ ≤ ⨆ p : stdSimplex ℝ A₁, holevoChi S₁ p :=
      le_ciSup hbdd₁ ⟨π₁, hπ₁⟩
    have hle2 : holevoChi S₂ π₂ ≤ ⨆ p : stdSimplex ℝ A₂, holevoChi S₂ p :=
      le_ciSup hbdd₂ ⟨π₂, hπ₂⟩
    linarith
  · have hprod : ∀ (p₁ : stdSimplex ℝ A₁) (p₂ : stdSimplex ℝ A₂),
        holevoChi S₁ p₁ + holevoChi S₂ p₂ ≤
          ⨆ π : stdSimplex ℝ (A₁ × A₂), holevoChi S₁₂ π := by
      intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
      change holevoChi S₁ π₁ + holevoChi S₂ π₂ ≤ _
      let π : A₁ × A₂ → ℝ := fun ij => π₁ ij.1 * π₂ ij.2
      have hπ : π ∈ stdSimplex ℝ (A₁ × A₂) := by
        refine ⟨fun ij => mul_nonneg (hπ₁.1 ij.1) (hπ₂.1 ij.2), ?_⟩
        rw [Fintype.sum_prod_type]
        simp_rw [π, ← Finset.mul_sum, hπ₂.2, mul_one]
        exact hπ₁.2
      have havg : avgState S₁₂ π = avgState S₁ π₁ ⊗ₖ avgState S₂ π₂ := by
        ext ⟨d₁, d₂⟩ ⟨d₁', d₂'⟩
        simp only [avgState, S₁₂, π, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type, Complex.ofReal_mul]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hchi : holevoChi S₁₂ π = holevoChi S₁ π₁ + holevoChi S₂ π₂ := by
        unfold holevoChi
        rw [havg, vnEntropy_kronecker_density
          (isDensityMatrix_avgState S₁ hS₁ π₁ hπ₁)
          (isDensityMatrix_avgState S₂ hS₂ π₂ hπ₂)]
        have hsum : ∑ ij : A₁ × A₂, π ij * vnEntropy (S₁₂ ij) =
            (∑ i, π₁ i * vnEntropy (S₁ i)) + (∑ j, π₂ j * vnEntropy (S₂ j)) := by
          have hstep : ∀ ij : A₁ × A₂, π ij * vnEntropy (S₁₂ ij) =
              π ij * vnEntropy (S₁ ij.1) + π ij * vnEntropy (S₂ ij.2) := fun ij => by
            rw [vnEntropy_kronecker_density (hS₁ ij.1) (hS₂ ij.2), mul_add]
          simp_rw [hstep, Finset.sum_add_distrib]
          congr 1
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [π]
            have : ∀ j, π₁ i * π₂ j * vnEntropy (S₁ i) = (π₁ i * vnEntropy (S₁ i)) * π₂ j :=
              fun j => by ring
            simp_rw [this, ← Finset.mul_sum, hπ₂.2, mul_one]
          · rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [π]
            have : ∀ i, π₁ i * π₂ j * vnEntropy (S₂ j) = π₁ i * (π₂ j * vnEntropy (S₂ j)) :=
              fun i => by ring
            simp_rw [this, ← Finset.sum_mul, hπ₁.2, one_mul]
        linarith
      rw [← hchi]
      exact le_ciSup hbdd₁₂ ⟨π, hπ⟩
    have h1 : ∀ p₂ : stdSimplex ℝ A₂,
        (⨆ p₁ : stdSimplex ℝ A₁, holevoChi S₁ p₁) ≤
          (⨆ π : stdSimplex ℝ (A₁ × A₂), holevoChi S₁₂ π) - holevoChi S₂ p₂ := by
      intro p₂
      refine ciSup_le fun p₁ => ?_
      linarith [hprod p₁ p₂]
    have h2 : (⨆ p₂ : stdSimplex ℝ A₂, holevoChi S₂ p₂) ≤
        (⨆ π : stdSimplex ℝ (A₁ × A₂), holevoChi S₁₂ π) -
          (⨆ p₁ : stdSimplex ℝ A₁, holevoChi S₁ p₁) := by
      refine ciSup_le fun p₂ => ?_
      linarith [h1 p₂]
    linarith
