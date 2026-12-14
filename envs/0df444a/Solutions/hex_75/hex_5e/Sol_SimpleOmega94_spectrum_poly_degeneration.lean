-- Prove2me | solution 1 for SimpleOmega94.spectrum_poly_degeneration
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:54:05.981909+00:00
-- url     : https://prove2.me/submissions/a8d21e58-7140-4744-b0cb-e989879152f9

import Definitions.hex_9c.hex_8d.Def_mme_tensor_bridge
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

universe u

open MME PiTensorProduct TensorProduct BigOperators

namespace SimpleOmega94.PolyDegeneration

private lemma toQ_zero_of_eq_zero {K : Type u} [Field K]
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)] :
    TensorQ.toQ (⟨V, (0 : PiTensorProduct K V)⟩ : TensorObj K 3) = 0 := by
  apply Quotient.sound
  refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => (0 : (TensorObj.zeroObj : TensorObj K 3).V _ →ₗ[K] V _))
        (0 : PiTensorProduct K (fun _ : Fin 3 => PUnit)) = 0
    exact map_zero _
  · show PiTensorProduct.map (fun _ => (0 : V _ →ₗ[K] PUnit)) (0 : PiTensorProduct K V) = 0
    exact map_zero _

private lemma restrict_smul_same {K : Type u} [Field K]
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (c : K) (t : PiTensorProduct K V) :
    TensorObj.Restrict (⟨V, c • t⟩ : TensorObj K 3) ⟨V, t⟩ := by
  let idMap : ∀ i : Fin 3, V i →ₗ[K] V i := fun _ => LinearMap.id
  refine ⟨Function.update idMap 0 (c • LinearMap.id), ?_⟩
  show PiTensorProduct.map (Function.update idMap 0 (c • LinearMap.id)) t = c • t
  have h := PiTensorProduct.map_update_smul (f := idMap) (0 : Fin 3) c (LinearMap.id : V 0 →ₗ[K] V 0)
  rw [Function.update_eq_self] at h
  rw [h, LinearMap.smul_apply, PiTensorProduct.map_id, LinearMap.id_apply]

private lemma restrict_add_same {K : Type u} [Field K]
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (t₁ t₂ : PiTensorProduct K V) :
    TensorObj.Restrict (⟨V, t₁ + t₂⟩ : TensorObj K 3)
      (TensorObj.add ⟨V, t₁⟩ ⟨V, t₂⟩) := by
  let f : ∀ i : Fin 3, V i × V i →ₗ[K] V i :=
    fun i => LinearMap.fst K (V i) (V i) + LinearMap.snd K (V i) (V i)
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (PiTensorProduct.map (fun i => LinearMap.inl K (V i) (V i)) t₁ +
       PiTensorProduct.map (fun i => LinearMap.inr K (V i) (V i)) t₂) = t₁ + t₂
  have h1 : (fun i => f i ∘ₗ LinearMap.inl K (V i) (V i)) = fun i => LinearMap.id := by
    funext i; ext x; simp [f]
  have h2 : (fun i => f i ∘ₗ LinearMap.inr K (V i) (V i)) = fun i => LinearMap.id := by
    funext i; ext x; simp [f]
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp, h1, h2,
    PiTensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]

private lemma phi_sum_smul_le {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → K) (X : ι → PiTensorProduct K V) :
    φ (TensorQ.toQ ⟨V, ∑ j ∈ s, c j • X j⟩) ≤
      ∑ j ∈ s, φ (TensorQ.toQ ⟨V, X j⟩) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [toQ_zero_of_eq_zero V, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hle1 : (tensorPreorder K).le
        (TensorQ.toQ ⟨V, c a • X a + ∑ j ∈ s, c j • X j⟩)
        (TensorQ.toQ ⟨V, c a • X a⟩ + TensorQ.toQ ⟨V, ∑ j ∈ s, c j • X j⟩) :=
      restrict_add_same V (c a • X a) (∑ j ∈ s, c j • X j)
    have hle2 : (tensorPreorder K).le
        (TensorQ.toQ ⟨V, c a • X a⟩) (TensorQ.toQ ⟨V, X a⟩) :=
      restrict_smul_same V (c a) (X a)
    calc φ (TensorQ.toQ ⟨V, c a • X a + ∑ j ∈ s, c j • X j⟩)
        ≤ φ (TensorQ.toQ ⟨V, c a • X a⟩ + TensorQ.toQ ⟨V, ∑ j ∈ s, c j • X j⟩) :=
          φ.monotone' hle1
      _ = φ (TensorQ.toQ ⟨V, c a • X a⟩) + φ (TensorQ.toQ ⟨V, ∑ j ∈ s, c j • X j⟩) :=
          map_add φ _ _
      _ ≤ φ (TensorQ.toQ ⟨V, X a⟩) + ∑ j ∈ s, φ (TensorQ.toQ ⟨V, X j⟩) :=
          add_le_add (φ.monotone' hle2) ih

private lemma phi_nonneg {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (x : TensorQ K 3) :
    0 ≤ φ x := by
  rw [← map_zero φ]
  exact φ.monotone' ((tensorPreorder K).zero_le x)

/-- The `n`-th Kronecker power ambient spaces of `V` (reusing `TensorObj.kronPow` so
`AddCommGroup`, `Module`, and `Module.Finite` instances are carried automatically). -/
private noncomputable abbrev kronSpace {K : Type u} [Field K] (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (n : ℕ) : TensorObj K 3 :=
  TensorObj.kronPow ⟨V, 0⟩ n

private noncomputable def kronStep {K : Type u} [Field K] (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (n : ℕ) :
    PiTensorProduct K V →ₗ[K]
      PiTensorProduct K (kronSpace (K := K) V n).V →ₗ[K]
        PiTensorProduct K (kronSpace (K := K) V (n + 1)).V :=
  MME.interchange

private noncomputable def powTensor {K : Type u} [Field K] (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)] :
    (n : ℕ) → PiTensorProduct K V → PiTensorProduct K (kronSpace (K := K) V n).V
  | 0, _ => (TensorObj.oneObj : TensorObj K 3).t
  | n + 1, t => kronStep V n t (powTensor V n t)

private lemma toQ_powTensor {K : Type u} [Field K] (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (t : PiTensorProduct K V) :
    ∀ n : ℕ, TensorQ.toQ (⟨(kronSpace (K := K) V n).V, powTensor V n t⟩ : TensorObj K 3) =
      (TensorQ.toQ (⟨V, t⟩ : TensorObj K 3)) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ']
    have hmul : TensorQ.toQ (⟨(kronSpace (K := K) V (n + 1)).V, powTensor V (n + 1) t⟩ : TensorObj K 3) =
        TensorQ.toQ (⟨V, t⟩ : TensorObj K 3) *
        TensorQ.toQ (⟨(kronSpace (K := K) V n).V, powTensor V n t⟩ : TensorObj K 3) := rfl
    rw [hmul, toQ_powTensor V t n]

private lemma exists_powTensor_poly {K : Type u} [Field K] (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (d : ℕ) (C : Fin (d + 1) → PiTensorProduct K V) :
    ∀ n : ℕ,
      ∃ D : Fin (n * d + 1) → PiTensorProduct K (kronSpace (K := K) V n).V,
        D 0 = powTensor V n (C 0) ∧
        ∀ ε : K, powTensor V n (∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k) =
          ∑ r : Fin (n * d + 1), ε ^ (r : ℕ) • D r
  | 0 => by
    refine ⟨fun _ => powTensor V 0 (C 0), rfl, fun ε => ?_⟩
    simp only [powTensor]
    symm
    rw [Finset.sum_eq_single (0 : Fin (0 * d + 1))]
    · simp only [Fin.val_zero, pow_zero]
      exact one_smul K _
    · intro r _ hr; exact absurd (Fin.ext (by have := r.2; simp at this ⊢; omega)) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1 => by
    obtain ⟨D, hD0, hD⟩ := exists_powTensor_poly V d C n
    let D' : Fin ((n + 1) * d + 1) → PiTensorProduct K (kronSpace (K := K) V (n + 1)).V :=
      fun m => ∑ k : Fin (d + 1), ∑ r : Fin (n * d + 1),
        if k.1 + r.1 = m.1 then kronStep V n (C k) (D r) else 0
    refine ⟨D', ?_, ?_⟩
    · simp only [D']
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (n * d + 1))]
        · simp [hD0, powTensor]
        · intro r _ hr
          have hne : (0 : Fin (d + 1)).1 + r.1 ≠ (0 : Fin ((n + 1) * d + 1)).1 := by
            intro h; apply hr; apply Fin.ext; simp at h ⊢; omega
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : k.1 + r.1 ≠ (0 : Fin ((n + 1) * d + 1)).1 := by
          intro h; apply hk; apply Fin.ext; simp at h ⊢; omega
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ε
      change kronStep V n (∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k)
          (powTensor V n (∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k)) = _
      have hmap1 : kronStep V n (∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k) =
          ∑ k : Fin (d + 1), kronStep V n (ε ^ (k : ℕ) • C k) :=
        map_sum (kronStep V n) _ _
      rw [hD ε, hmap1, LinearMap.sum_apply]
      have hLHS :
          (∑ k : Fin (d + 1), (kronStep V n (ε ^ (k : ℕ) • C k))
            (∑ r : Fin (n * d + 1), ε ^ (r : ℕ) • D r)) =
          ∑ k : Fin (d + 1), ∑ r : Fin (n * d + 1),
            ε ^ (k.1 + r.1) • kronStep V n (C k) (D r) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_smul, ← pow_add]
      rw [hLHS]
      have hRHS :
          (∑ m : Fin ((n + 1) * d + 1), ε ^ (m : ℕ) • D' m) =
          ∑ k : Fin (d + 1), ∑ r : Fin (n * d + 1),
            ∑ m : Fin ((n + 1) * d + 1),
              if k.1 + r.1 = m.1 then ε ^ (m : ℕ) • kronStep V n (C k) (D r) else 0 := by
        simp only [D', Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      rw [hRHS]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
      have hlt : k.1 + r.1 < (n + 1) * d + 1 := by
        have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
        have hr : r.1 ≤ n * d := Nat.lt_succ_iff.mp r.2
        have hmul : (n + 1) * d = d + n * d := by ring
        omega
      let m₀ : Fin ((n + 1) * d + 1) := ⟨k.1 + r.1, hlt⟩
      symm
      rw [Finset.sum_eq_single m₀]
      · simp [m₀]
      · intro m _ hm
        have hne : k.1 + r.1 ≠ m.1 := fun h => hm (Fin.ext h.symm)
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_lagrange_weights_zero {K : Type u} [Field K] [Infinite K] (m : ℕ) :
    ∃ (a w : Fin m → K),
      (∀ j : Fin m, a j ≠ 0) ∧
      ∀ r : Fin m, ∑ j : Fin m, w j * (a j) ^ (r : ℕ) = if r.1 = 0 then 1 else 0 := by
  have hinf : Infinite {x : K // x ≠ 0} := by
    have hs : ({x : K | x ≠ 0} : Set K).Infinite := by
      have h1 : (Set.univ \ ({0} : Set K)).Infinite :=
        Set.infinite_univ.sdiff (Set.finite_singleton 0)
      exact h1.mono (fun x hx => hx.2)
    exact hs.to_subtype
  let emb : ℕ ↪ {x : K // x ≠ 0} := Infinite.natEmbedding {x : K // x ≠ 0}
  let a : Fin m → K := fun j => (emb j.1).1
  have ha_ne : ∀ j : Fin m, a j ≠ 0 := fun j => (emb j.1).2
  have ha_inj : Set.InjOn a ↑(Finset.univ : Finset (Fin m)) := by
    intro i _ j _ h
    have hsub : emb i.1 = emb j.1 := Subtype.ext h
    exact Fin.ext (emb.injective hsub)
  let w : Fin m → K := fun j => (Lagrange.basis Finset.univ a j).eval 0
  refine ⟨a, w, ha_ne, fun r => ?_⟩
  let P : Polynomial K := Polynomial.X ^ (r : ℕ)
  have hdeg : P.degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : P.degree = (r : ℕ) := Polynomial.degree_X_pow (r : ℕ)
    rw [h1]
    exact_mod_cast r.2
  have hinterp : Lagrange.interpolate Finset.univ a (fun j => P.eval (a j)) = P :=
    (Lagrange.eq_interpolate ha_inj hdeg).symm
  have heval := congrArg (Polynomial.eval (0 : K)) hinterp
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, P, Polynomial.eval_pow, Polynomial.eval_X] at heval
  have hcomm : (∑ j : Fin m, w j * (a j) ^ (r : ℕ)) =
      ∑ j : Fin m, (a j) ^ (r : ℕ) * (Lagrange.basis Finset.univ a j).eval 0 :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm, heval]
  cases hr : (r : ℕ) with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

private lemma le_of_pow_le_linear_mul_pow {x B : ℝ} {d : ℕ}
    (hB : 0 ≤ B)
    (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ ((n * d + 1 : ℕ) : ℝ) * B ^ n) :
    x ≤ B := by
  by_contra hlt
  push Not at hlt
  by_cases hB0 : B = 0
  · have h1 := h 1 (le_refl 1)
    rw [hB0] at h1 hlt
    simp at h1
    linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set ε : ℝ := (x - B) / B
    have hε_pos : 0 < ε := div_pos (by linarith) hBpos
    have h1ε : 1 + ε = x / B := by
      simp only [ε]; field_simp [ne_of_gt hBpos]; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (((2 * d + 1 : ℕ) : ℝ) / ε ^ 2))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have : (1 : ℕ) < k := by exact_mod_cast this
      omega
    have hk_gt : ((2 * d + 1 : ℕ) : ℝ) / ε ^ 2 < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep := h (2 * k) (by omega)
    have hBn_pos : 0 < B ^ (2 * k) := pow_pos hBpos (2 * k)
    have hdiv : (1 + ε) ^ (2 * k) ≤ ((2 * k * d + 1 : ℕ) : ℝ) := by
      rw [h1ε, div_pow, div_le_iff₀ hBn_pos]
      exact hstep
    have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hsq : ((k : ℝ) * ε) ^ 2 ≤ (1 + ε) ^ (2 * k) := by
      have hpos1 : 0 ≤ (k : ℝ) * ε := by positivity
      have hle1 : (k : ℝ) * ε ≤ (1 + ε) ^ k := by linarith
      calc ((k : ℝ) * ε) ^ 2
          ≤ ((1 + ε) ^ k) ^ 2 := by nlinarith
        _ = (1 + ε) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hbig : ((2 * k * d + 1 : ℕ) : ℝ) < ((k : ℝ) * ε) ^ 2 := by
      have hmul : ((2 * d + 1 : ℕ) : ℝ) < (k : ℝ) * ε ^ 2 :=
        (div_lt_iff₀ (pow_pos hε_pos 2)).mp hk_gt
      have hlin : ((2 * k * d + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) := by
        have hnat : 2 * k * d + 1 ≤ k * (2 * d + 1) := by
          have : k * (2 * d + 1) = 2 * k * d + k := by ring
          omega
        exact_mod_cast hnat
      have hstrict : (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) < (k : ℝ) * ((k : ℝ) * ε ^ 2) :=
        mul_lt_mul_of_pos_left hmul hk_pos
      calc ((2 * k * d + 1 : ℕ) : ℝ)
          ≤ (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) := hlin
        _ < (k : ℝ) * ((k : ℝ) * ε ^ 2) := hstrict
        _ = ((k : ℝ) * ε) ^ 2 := by ring
    linarith

end SimpleOmega94.PolyDegeneration

open SimpleOmega94.PolyDegeneration in
theorem solution {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (d : ℕ) (C : Fin (d + 1) → PiTensorProduct K V) (B : ℝ)
    (hB : ∀ ε : K, ε ≠ 0 →
      φ (MME.TensorQ.toQ ⟨V, ∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k⟩) ≤ B) :
    φ (MME.TensorQ.toQ ⟨V, C 0⟩) ≤ B := by
  have hB_nonneg : 0 ≤ B := by
    have h1 := hB 1 one_ne_zero
    have hnn := phi_nonneg φ
      (MME.TensorQ.toQ ⟨V, ∑ k : Fin (d + 1), (1 : K) ^ (k : ℕ) • C k⟩)
    linarith
  refine le_of_pow_le_linear_mul_pow (d := d) hB_nonneg fun n _ => ?_
  obtain ⟨D, hD0, hD⟩ := exists_powTensor_poly V d C n
  obtain ⟨a, w, ha_ne, hlag⟩ := exists_lagrange_weights_zero (K := K) (n * d + 1)
  have hcomb : powTensor V n (C 0) =
      ∑ j : Fin (n * d + 1), w j •
        powTensor V n (∑ k : Fin (d + 1), (a j) ^ (k : ℕ) • C k) := by
    simp_rw [hD, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (n * d + 1),
        (∑ j : Fin (n * d + 1), (w j * (a j) ^ (r : ℕ)) • D r) =
          (if r.1 = 0 then (1 : K) else 0) • D r := by
      intro r
      rw [← Finset.sum_smul, hlag r]
    simp_rw [hinner]
    symm
    rw [Finset.sum_eq_single (0 : Fin (n * d + 1))]
    · simp [hD0]
    · intro r _ hr
      have hr0 : r.1 ≠ 0 := by
        intro h; apply hr; apply Fin.ext; simpa using h
      simp [hr0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpow : (φ (MME.TensorQ.toQ ⟨V, C 0⟩)) ^ n =
      φ (MME.TensorQ.toQ ⟨(kronSpace (K := K) V n).V, powTensor V n (C 0)⟩) := by
    rw [toQ_powTensor V (C 0) n, map_pow]
  rw [hpow, hcomb]
  calc φ (MME.TensorQ.toQ ⟨(kronSpace (K := K) V n).V,
          ∑ j : Fin (n * d + 1), w j •
            powTensor V n (∑ k : Fin (d + 1), (a j) ^ (k : ℕ) • C k)⟩)
      ≤ ∑ j : Fin (n * d + 1),
          φ (MME.TensorQ.toQ ⟨(kronSpace (K := K) V n).V,
            powTensor V n (∑ k : Fin (d + 1), (a j) ^ (k : ℕ) • C k)⟩) :=
        phi_sum_smul_le φ (kronSpace (K := K) V n).V Finset.univ w _
    _ = ∑ j : Fin (n * d + 1),
          (φ (MME.TensorQ.toQ ⟨V, ∑ k : Fin (d + 1), (a j) ^ (k : ℕ) • C k⟩)) ^ n := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toQ_powTensor V _ n, map_pow]
    _ ≤ ∑ _j : Fin (n * d + 1), B ^ n := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hnn := phi_nonneg φ
          (MME.TensorQ.toQ ⟨V, ∑ k : Fin (d + 1), (a j) ^ (k : ℕ) • C k⟩)
        exact pow_le_pow_left₀ hnn (hB (a j) (ha_ne j)) n
    _ = ((n * d + 1 : ℕ) : ℝ) * B ^ n := by
        simp [Finset.sum_const, nsmul_eq_mul]
