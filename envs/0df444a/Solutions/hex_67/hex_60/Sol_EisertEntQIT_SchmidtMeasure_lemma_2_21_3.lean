-- Prove2me | solution 3 for EisertEntQIT.SchmidtMeasure.lemma_2_21
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T06:35:36.136428+00:00
-- url     : https://prove2.me/submissions/6f6b6dbc-e3bf-491b-9308-0c534d29ab52

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

section S221

/-- Reindex a pure decomposition over a finite type to one over `Fin m`. -/
theorem s221_reindex {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {κ : Type*} [Fintype κ] (σ : Op ι) (p : κ → ℝ) (φ : κ → Vec ι)
    (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) (hu : ∀ j, IsUnitVec (φ j))
    (hs : σ = ∑ j, (p j : ℂ) • proj (φ j)) :
    ∃ (m : ℕ) (p' : Fin m → ℝ) (φ' : Fin m → Vec ι), IsPureDecomp σ p' φ' ∧
      ∑ j, p' j * schmidtMeasurePure (φ' j) = ∑ j, p j * schmidtMeasurePure (φ j) := by
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun j => p (e.symm j), fun j => φ (e.symm j), ⟨fun j => hp _, ?_,
    fun j => hu _, ?_⟩, ?_⟩
  · rw [Equiv.sum_comp e.symm p]; exact h1
  · rw [hs]; exact (Equiv.sum_comp e.symm (fun j => (p j : ℂ) • proj (φ j))).symm
  · exact Equiv.sum_comp e.symm (fun j => p j * schmidtMeasurePure (φ j))

/-- Every state has a finite pure-state decomposition (spectral theorem). -/
theorem s221_exists {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (σ : Op ι) (hσ : IsDensity σ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ := by
  have hH : σ.IsHermitian := hσ.1.isHermitian
  set U : Matrix (Config ι) (Config ι) ℂ := ((hH.eigenvectorUnitary : unitaryGroup (Config ι) ℂ) : Matrix (Config ι) (Config ι) ℂ) with hU
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  obtain ⟨m, p, φ, hd, -⟩ := s221_reindex σ hH.eigenvalues (fun i x => U x i)
    (fun i => hσ.1.eigenvalues_nonneg i)
    (by
      have := hH.trace_eq_sum_eigenvalues
      rw [hσ.2] at this
      have h' : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = 1 := by push_cast; exact this.symm
      exact_mod_cast h')
    (fun i => by
      have h := congrFun (congrFun hUU i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at h
      unfold IsUnitVec
      have h2 : ((∑ x, Complex.normSq (U x i) : ℝ) : ℂ) = 1 := by
        rw [← h]; push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      exact_mod_cast h2)
    (by
      conv_lhs => rw [hH.spectral_theorem]
      ext x y
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply, proj,
        vecMulVec, Matrix.diagonal, hU]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
  exact ⟨m, p, φ, hd⟩


/-- The grouped tensor product of two vectors. -/
def s221gv {N : ℕ} {ι ι' : Fin N → Type*} (a : Vec ι) (b : Vec ι') : Vec (fun k => ι k × ι' k) :=
  fun x => a (fun k => (x k).1) * b (fun k => (x k).2)

/-- Splitting a grouped configuration into its two halves. -/
def s221E {N : ℕ} {ι ι' : Fin N → Type*} : Config (fun k => ι k × ι' k) ≃ Config ι × Config ι' where
  toFun x := (fun k => (x k).1, fun k => (x k).2)
  invFun u k := (u.1 k, u.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

theorem s221_sum_split {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] {M : Type*} [AddCommMonoid M] (f : Config ι → Config ι' → M) :
    ∑ x : Config (fun k => ι k × ι' k), f (fun k => (x k).1) (fun k => (x k).2) =
      ∑ u, ∑ v, f u v := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (s221E (ι := ι) (ι' := ι')) (fun u => f u.1 u.2)

theorem s221_unit {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] (a : Vec ι) (b : Vec ι') (ha : IsUnitVec a) (hb : IsUnitVec b) :
    IsUnitVec (s221gv a b) := by
  unfold IsUnitVec s221gv at *
  simp only [Complex.normSq_mul]
  rw [s221_sum_split (fun u v => Complex.normSq (a u) * Complex.normSq (b v)),
    ← Finset.sum_mul_sum, ha, hb, one_mul]

theorem s221_kron {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] {m m' : ℕ} (σ : Op ι) (ρ : Op ι') (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (q : Fin m' → ℝ) (χ : Fin m' → Vec ι')
    (hσ : σ = ∑ j, (p j : ℂ) • proj (φ j)) (hρ : ρ = ∑ j, (q j : ℂ) • proj (χ j)) :
    groupedKron σ ρ = ∑ jl : Fin m × Fin m',
      ((p jl.1 * q jl.2 : ℝ) : ℂ) • proj (s221gv (φ jl.1) (χ jl.2)) := by
  subst hσ hρ
  ext x y
  simp only [groupedKron, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply,
    Pi.star_apply, s221gv, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem s221_basis {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (ψ : Vec ι) : HasProductDecomp ψ (Fintype.card (Config ι)) := by
  classical
  let e := Fintype.equivFin (Config ι)
  refine ⟨fun j => ψ (e.symm j), fun j k i => if i = (e.symm j) k then 1 else 0, ?_⟩
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, productVec, smul_eq_mul, Finset.prod_boole]
  rw [Finset.sum_eq_single (e y)]
  · simp
  · intro b _ hb
    have hne : y ≠ e.symm b := fun h => hb (by rw [h]; simp)
    rw [if_neg, mul_zero]
    intro hall
    exact hne (funext fun i => hall i (Finset.mem_univ _))
  · simp

theorem s221_rank_spec {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (ψ : Vec ι) : HasProductDecomp ψ (tensorRank ψ) :=
  Nat.sInf_mem (s := {R : ℕ | HasProductDecomp ψ R}) ⟨_, s221_basis ψ⟩

theorem s221_rank_pos {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (ψ : Vec ι) (h : IsUnitVec ψ) : 0 < tensorRank ψ := by
  rcases Nat.eq_zero_or_pos (tensorRank ψ) with h0 | h0
  · exfalso
    have hd : HasProductDecomp ψ 0 := h0 ▸ s221_rank_spec ψ
    obtain ⟨α, φ, hψ⟩ := hd
    have hz : ψ = 0 := by rw [hψ]; simp
    unfold IsUnitVec at h
    rw [hz] at h
    simp at h
  · exact h0

theorem s221_rank_mul {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)] (a : Vec ι) (b : Vec ι') :
    tensorRank (s221gv a b) ≤ tensorRank a * tensorRank b := by
  obtain ⟨α, φ, ha⟩ := s221_rank_spec a
  obtain ⟨β, χ, hb⟩ := s221_rank_spec b
  apply Nat.sInf_le
  let e := (finProdFinEquiv (m := tensorRank a) (n := tensorRank b)).symm
  refine ⟨fun j => α (e j).1 * β (e j).2,
    fun j k uv => φ (e j).1 k uv.1 * χ (e j).2 k uv.2, ?_⟩
  show s221gv a b = ∑ j, (α (e j).1 * β (e j).2) •
    productVec (fun k (uv : ι k × ι' k) => φ (e j).1 k uv.1 * χ (e j).2 k uv.2)
  rw [Equiv.sum_comp e (fun il : Fin (tensorRank a) × Fin (tensorRank b) => (α il.1 * β il.2) •
    productVec (fun k (uv : ι k × ι' k) => φ il.1 k uv.1 * χ il.2 k uv.2))]
  funext x
  simp only [s221gv, ha, hb, Finset.sum_apply, Pi.smul_apply, productVec, smul_eq_mul,
    Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem s221_smp_nonneg {N : ℕ} {κ : Fin N → Type*} [∀ k, Fintype (κ k)] (ψ : Vec κ) :
    0 ≤ schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  rcases Nat.eq_zero_or_pos (tensorRank ψ) with h | h
  · rw [h]; simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)

theorem s221_smp {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)] (a : Vec ι) (b : Vec ι') (ha : IsUnitVec a) (hb : IsUnitVec b) :
    schmidtMeasurePure (s221gv a b) ≤ schmidtMeasurePure a + schmidtMeasurePure b := by
  have pa := s221_rank_pos a ha
  have pb := s221_rank_pos b hb
  unfold schmidtMeasurePure
  rcases Nat.eq_zero_or_pos (tensorRank (s221gv a b)) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
    have := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ tensorRank a by exact_mod_cast pa)
    have := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ tensorRank b by exact_mod_cast pb)
    linarith
  · rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h)
      (by exact_mod_cast s221_rank_mul a b)

theorem s221_bdd {N : ℕ} {κ : Fin N → Type*} [∀ k, Fintype (κ k)] (τ : Op κ) :
    BddBelow {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec κ),
      IsPureDecomp τ p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)} := by
  refine ⟨0, ?_⟩
  rintro e ⟨m, p, φ, hd, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hd.1 j) (s221_smp_nonneg _)

theorem s221_main {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)] (σ : Op ι) (ρ : Op ι') (hσ : IsDensity σ) (hρ : IsDensity ρ) :
    schmidtMeasure (groupedKron σ ρ) ≤ schmidtMeasure σ + schmidtMeasure ρ := by
  have key : ∀ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ →
      ∀ (m' : ℕ) (q : Fin m' → ℝ) (χ : Fin m' → Vec ι'), IsPureDecomp ρ q χ →
      schmidtMeasure (groupedKron σ ρ) ≤
        ∑ j, p j * schmidtMeasurePure (φ j) + ∑ l, q l * schmidtMeasurePure (χ l) := by
    intro m p φ hp m' q χ hq
    obtain ⟨M, P, Φ, hD, hv⟩ := s221_reindex (groupedKron σ ρ)
      (fun jl : Fin m × Fin m' => p jl.1 * q jl.2) (fun jl => s221gv (φ jl.1) (χ jl.2))
      (fun jl => mul_nonneg (hp.1 _) (hq.1 _))
      (by rw [Fintype.sum_prod_type, ← hp.2.1]
          refine Finset.sum_congr rfl fun j _ => ?_
          show ∑ l, p j * q l = p j
          rw [← Finset.mul_sum, hq.2.1, mul_one])
      (fun jl => s221_unit _ _ (hp.2.2.1 _) (hq.2.2.1 _))
      (s221_kron σ ρ p φ q χ hp.2.2.2 hq.2.2.2)
    calc schmidtMeasure (groupedKron σ ρ)
        ≤ ∑ j, P j * schmidtMeasurePure (Φ j) := csInf_le (s221_bdd _) ⟨M, P, Φ, hD, rfl⟩
      _ = ∑ jl : Fin m × Fin m', p jl.1 * q jl.2 * schmidtMeasurePure (s221gv (φ jl.1) (χ jl.2)) := hv
      _ ≤ ∑ jl : Fin m × Fin m', p jl.1 * q jl.2 *
            (schmidtMeasurePure (φ jl.1) + schmidtMeasurePure (χ jl.2)) :=
          Finset.sum_le_sum fun jl _ => mul_le_mul_of_nonneg_left
            (s221_smp _ _ (hp.2.2.1 _) (hq.2.2.1 _)) (mul_nonneg (hp.1 _) (hq.1 _))
      _ = ∑ j, p j * schmidtMeasurePure (φ j) + ∑ l, q l * schmidtMeasurePure (χ l) := by
          rw [Fintype.sum_prod_type]
          simp only [mul_add, Finset.sum_add_distrib]
          have e1 : ∀ j, ∑ l, p j * q l * schmidtMeasurePure (φ j) =
              p j * schmidtMeasurePure (φ j) := fun j => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hq.2.1]; ring
          have e2 : ∑ j, ∑ l, p j * q l * schmidtMeasurePure (χ l) =
              ∑ l, q l * schmidtMeasurePure (χ l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, hp.2.1]; ring
          simp only [e1]
          rw [e2]
  obtain ⟨m0, p0, φ0, h0⟩ := s221_exists σ hσ
  obtain ⟨m1, q1, χ1, h1⟩ := s221_exists ρ hρ
  have hB : ∀ (m' : ℕ) (q : Fin m' → ℝ) (χ : Fin m' → Vec ι'), IsPureDecomp ρ q χ →
      schmidtMeasure (groupedKron σ ρ) - ∑ l, q l * schmidtMeasurePure (χ l) ≤
        schmidtMeasure σ := by
    intro m' q χ hq
    refine le_csInf ⟨_, m0, p0, φ0, h0, rfl⟩ ?_
    rintro e ⟨m, p, φ, hp, rfl⟩
    have := key m p φ hp m' q χ hq
    linarith
  have : schmidtMeasure (groupedKron σ ρ) - schmidtMeasure σ ≤ schmidtMeasure ρ := by
    refine le_csInf ⟨_, m1, q1, χ1, h1, rfl⟩ ?_
    rintro e ⟨m', q, χ, hq, rfl⟩
    have := hB m' q χ hq
    linarith
  linarith

end S221

end EisertEntQIT.SchmidtMeasure

open EisertEntQIT.SchmidtMeasure in
theorem solution {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (ρ : Op ι') (hσ : IsDensity σ) (hρ : IsDensity ρ) :
    schmidtMeasure (groupedKron σ ρ) ≤ schmidtMeasure σ + schmidtMeasure ρ :=
  s221_main σ ρ hσ hρ
