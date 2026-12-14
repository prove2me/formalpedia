-- Prove2me | solution 1 for PathRecording.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:30:17.895485+00:00
-- url     : https://prove2.me/submissions/3bedcc4f-f0cf-4e07-9e57-b4222c390e6f

import Mathlib
import Definitions.hex_68.hex_2f.Def_PathRecording_adversary

set_option autoImplicit false

open PathRecording

open Matrix MeasureTheory

namespace P2M_ab46365f

open Kronecker

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {N : ℕ}

/-- The matrix entry `g ↦ ⟨y|ρ(g)|x⟩` as a continuous map. -/
noncomputable def entryC (ρ : UnitaryRep G N) (y x : Fin N) : C(G, ℂ) :=
  ⟨fun g => ρ.mat g y x, ρ.continuous_mat_apply y x⟩

/-- The path matrix element `g ↦ ⟨y⃗|ρ^{⊗t}(g)|x⃗⟩` as a continuous map. -/
noncomputable def tpC (ρ : UnitaryRep G N) (t : ℕ) (p : PathIdx N t) : C(G, ℂ) :=
  ⟨fun g => tensorPow ρ t g p.2 p.1,
      by
        simp only [tensorPow, WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
        exact continuous_finsetProd _ fun i _ => ρ.continuous_mat_apply (p.2 i) (p.1 i)⟩

lemma thetaVec_eq (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N) (t : ℕ)
    (p : PathIdx N t) : thetaVec μ ρ t p = ContinuousMap.toLp 2 μ ℂ (tpC ρ t p) := rfl

lemma entryLinf_smul_toLp (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N)
    (y x : Fin N) (f : C(G, ℂ)) :
    (entryLinf μ ρ y x • ContinuousMap.toLp 2 μ ℂ f : Lp ℂ 2 μ) =
      ContinuousMap.toLp 2 μ ℂ (entryC ρ y x * f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (entryLinf μ ρ y x) (ContinuousMap.toLp 2 μ ℂ f),
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℂ) (entryC ρ y x),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) f,
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (entryC ρ y x * f)]
    with g h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply', smul_eq_mul]
  have h2' : (entryLinf μ ρ y x : G → ℂ) g = entryC ρ y x g := h2
  rw [h2', h3]
  rfl

lemma entry_mul_tp (ρ : UnitaryRep G N) (t : ℕ) (y x : Fin N) (p : PathIdx N t) :
    entryC ρ y x * tpC ρ t p =
      tpC ρ (t + 1) (Fin.snoc (α := fun _ => Fin N) p.1 x, Fin.snoc (α := fun _ => Fin N) p.2 y) := by
  ext g
  simp only [ContinuousMap.mul_apply, entryC, tpC, ContinuousMap.coe_mk, tensorPow,
    WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
  rw [Fin.prod_univ_castSucc]
  simp [mul_comm]

/-- The span of the path matrix elements at level `t`. -/
noncomputable def W (ρ : UnitaryRep G N) (t : ℕ) : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (Set.range (tpC ρ t))

lemma mul_mem_W (ρ : UnitaryRep G N) (t : ℕ) (y x : Fin N) (f : C(G, ℂ)) (hf : f ∈ W ρ t) :
    entryC ρ y x * f ∈ W ρ (t + 1) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    rw [entry_mul_tp]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

lemma run_mem (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N) (B : Type) [Fintype B]
    [DecidableEq B] (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) (i : ℕ) :
    ∀ k, ∃ F ∈ W ρ i, uncompressedRun μ B ρ A ψ i k = ContinuousMap.toLp 2 μ ℂ F := by
  induction i with
  | zero =>
    intro k
    let p₀ : PathIdx N 0 := (fun j => j.elim0, fun j => j.elim0)
    refine ⟨ψ k • tpC ρ 0 p₀, Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₀, rfl⟩), ?_⟩
    have h1 : tpC ρ 0 p₀ = ContinuousMap.const G (1 : ℂ) := by
      ext g
      simp [tpC, tensorPow, WildeQIT.Schumacher.tensorPow]
    rw [h1, map_smul]
    rfl
  | succ i ih =>
    intro k
    choose F hF hFeq using ih
    refine ⟨∑ x, entryC ρ k.1 x * ∑ j, (A i : Matrix (Fin N × B) (Fin N × B) ℂ) (x, k.2) j • F j,
      ?_, ?_⟩
    · apply Submodule.sum_mem
      intro x _
      apply mul_mem_W
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (hF j)
    · simp only [uncompressedRun, oracleAB, localApply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← entryLinf_smul_toLp, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hFeq j, map_smul]

lemma entry_mem (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N) (t : ℕ)
    (S : SchurWeylData ρ t) (l : S.ι) (X X' : Fin (S.dG l)) :
    ContinuousMap.toLp 2 μ ℂ (entryC (S.irrep l) X X') ∈ matrixCoeffSpace μ S := by
  have hd : 0 < S.dG l := (S.irrep_irreducible l).1
  have hs : ((Real.sqrt (S.dG l : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have h : matrixCoeff μ S ⟨l, (X', X)⟩ = ((Real.sqrt (S.dG l : ℝ) : ℝ) : ℂ) •
      ContinuousMap.toLp 2 μ ℂ (entryC (S.irrep l) X X') := by
    rw [← map_smul]
    simp only [matrixCoeff]
    congr 1
  have h2 : ContinuousMap.toLp 2 μ ℂ (entryC (S.irrep l) X X') =
      ((Real.sqrt (S.dG l : ℝ) : ℝ) : ℂ)⁻¹ • matrixCoeff μ S ⟨l, (X', X)⟩ := by
    rw [h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

lemma bd_mem (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N) (t : ℕ)
    (S : SchurWeylData ρ t) (a b : S.SchurIdx) :
    ∃ F : C(G, ℂ), ContinuousMap.toLp 2 μ ℂ F ∈ matrixCoeffSpace μ S ∧
      ∀ g, F g = (blockDiagonal' fun l => (S.irrep l).mat g ⊗ₖ
        (1 : Matrix (Fin (S.dA l)) (Fin (S.dA l)) ℂ)) a b := by
  obtain ⟨l, X, T⟩ := a
  obtain ⟨l', X', T'⟩ := b
  by_cases h : l = l'
  · subst h
    refine ⟨(1 : Matrix (Fin (S.dA l)) (Fin (S.dA l)) ℂ) T T' • entryC (S.irrep l) X X', ?_, ?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (entry_mem μ ρ t S l X X')
    · intro g
      rw [blockDiagonal'_apply_eq, kroneckerMap_apply]
      simp [entryC, mul_comm]
  · refine ⟨0, by simp, fun g => ?_⟩
    rw [blockDiagonal'_apply_ne _ _ _ h]
    simp

lemma tp_mem (μ : Measure G) [IsFiniteMeasure μ] (ρ : UnitaryRep G N) (t : ℕ)
    (S : SchurWeylData ρ t) (p : PathIdx N t) :
    ContinuousMap.toLp 2 μ ℂ (tpC ρ t p) ∈ matrixCoeffSpace μ S := by
  choose F hF hFg using bd_mem μ ρ t S
  have key : tpC ρ t p = ∑ b, ∑ a, (star (S.schur a p.2) * S.schur b p.1) • F a b := by
    ext g
    have h1 : tensorPow ρ t g = S.schurᴴ * (blockDiagonal' fun l => (S.irrep l).mat g ⊗ₖ
        (1 : Matrix (Fin (S.dA l)) (Fin (S.dA l)) ℂ)) * S.schur := by
      rw [← S.schur_intertwines g]
      simp only [← Matrix.mul_assoc]
      rw [S.schur_isometry, Matrix.one_mul, Matrix.mul_assoc, S.schur_isometry, Matrix.mul_one]
    simp only [tpC, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hFg]
    rw [h1, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [key, map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hF a b)

end P2M_ab46365f

theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {N : ℕ} (ρ : UnitaryRep G N) (B : Type) [Fintype B] [DecidableEq B]
    (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) (i : ℕ) (k : Fin N × B) :
    uncompressedRun μ B ρ A ψ i k ∈ Set.range (theta μ ρ i) ∧
    ∀ S : SchurWeylData ρ i, uncompressedRun μ B ρ A ψ i k ∈ matrixCoeffSpace μ S := by
  obtain ⟨F, hF, hFeq⟩ := P2M_ab46365f.run_mem μ ρ B A ψ i k
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hF
    refine ⟨c, ?_⟩
    rw [hFeq, ← hc, map_sum]
    simp only [theta, map_smul, P2M_ab46365f.thetaVec_eq]
  · intro S
    rw [hFeq]
    have hle : P2M_ab46365f.W ρ i ≤ Submodule.comap (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap
        (matrixCoeffSpace μ S) := by
      rw [P2M_ab46365f.W, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact P2M_ab46365f.tp_mem μ ρ i S p
    exact hle hF

