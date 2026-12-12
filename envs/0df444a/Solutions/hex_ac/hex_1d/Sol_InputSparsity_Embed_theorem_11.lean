-- Prove2me | solution 1 for InputSparsity.Embed.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:51:29.96837+00:00
-- url     : https://prove2.me/submissions/47d0b56f-5770-4dcd-9254-edbd6d3733f8

import Mathlib
import Definitions.hex_a6.hex_c0.Def_InputSparsity_Embed_SparseEmbedding

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open InputSparsity.Embed Matrix
namespace SparseProof
variable {n d r t : ℕ}

def factor (ω : Omega n t) (i j : Fin n) : ℝ :=
  if i = j then 0 else if ω.1 i = ω.1 j then sgn (ω.2 i) * sgn (ω.2 j) else 0

lemma sign_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

lemma factor_symm (ω : Omega n t) (i j : Fin n) : factor ω i j = factor ω j i := by
  simp only [factor]
  simp only [eq_comm, mul_comm]

lemma factor_formula (ω : Omega n t) (i j : Fin n) :
    ((sketch ω.1 ω.2)ᵀ * sketch ω.1 ω.2 - 1 : Matrix (Fin n) (Fin n) ℝ) i j = factor ω i j := by
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [transpose_apply, sketch, Dmat, mul_diagonal, Phi, one_apply]
  have h : (∑ a, ((if ω.1 i = a then (1:ℝ) else 0) * sgn (ω.2 i)) *
        ((if ω.1 j = a then (1:ℝ) else 0) * sgn (ω.2 j))) =
        (if ω.1 i = ω.1 j then sgn (ω.2 i) * sgn (ω.2 j) else 0) := by
    rw [Finset.sum_eq_single (ω.1 i)]
    · by_cases he : ω.1 i = ω.1 j
      · simp [he]
      · simp [he, Ne.symm he]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [factor, ← sq, sign_sq]
  · simp [factor, hij]

lemma collision_count (i j : Fin n) (hij : i ≠ j) :
    (∑ h : Fin n → Fin t, if h i = h j then (1:ℝ) else 0) * t =
        Fintype.card (Fin n → Fin t) := by
  let e := Equiv.piSplitAt i (fun _ => Fin t)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.card_congr e, Fintype.card_prod]
  simp only [e, Equiv.piSplitAt_symm_apply, Ne.symm hij, ↓reduceDIte, Fintype.card_fin]
  simp [mul_comm]

lemma factor_variance (i j : Fin n) (hij : i ≠ j) :
    (∑ ω : Omega n t, factor ω i j ^ 2) * t = Fintype.card (Omega n t) := by
  have h : ∀ ω : Omega n t, factor ω i j ^ 2 = if ω.1 i = ω.1 j then (1:ℝ) else 0 := by
    intro ω
    unfold factor
    split_ifs <;> simp_all only [mul_pow, sign_sq, mul_one, ne_eq, not_true_eq_false,
      OfNat.ofNat_ne_zero, zero_pow, not_false_eq_true]
  simp_rw [h]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
  simp_rw [collision_count i j hij]
  simp [Omega, mul_comm]

lemma factor_vanish {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ∑ ω : Omega n t, factor ω i j * factor ω k l = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro h _
  let e := Equiv.piSplitAt i (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  simp only [Fintype.sum_bool, factor, e, Equiv.piSplitAt_symm_apply, Ne.symm hij,
    Ne.symm hik, Ne.symm hil, ↓reduceDIte]
  split_ifs <;> try simp only [show sgn false = -1 by rfl, show sgn true = 1 by rfl]
  all_goals ring

abbrev Pair (n : ℕ) := Fin n × Fin n

lemma factor_cov {i j k l : Fin n} (hij : i ≠ j) :
    (∑ ω : Omega n t, factor ω i j * factor ω k l) * t =
    (if (k,l) = (i,j) then (Fintype.card (Omega n t) : ℝ) else 0) +
    (if (k,l) = (j,i) then (Fintype.card (Omega n t) : ℝ) else 0) := by
  by_cases he : (k,l) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp only [↓reduceIte, Prod.mk.injEq, hij, false_and, add_zero, ← sq]
    exact factor_variance k l hij
  by_cases he' : (k,l) = (j,i)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    simp only [if_neg he, zero_add, ↓reduceIte]
    simp_rw [factor_symm _ k l, ← sq]
    exact factor_variance l k hij
  rw [if_neg he, if_neg he', zero_add]
  by_cases h : i ≠ k ∧ i ≠ l
  · rw [factor_vanish hij h.1 h.2, zero_mul]
  · have h' : j ≠ k ∧ j ≠ l := by grind
    simp_rw [factor_symm _ i j]
    rw [factor_vanish hij.symm h'.1 h'.2, zero_mul]

def err (ω : Omega n t) (x y : Fin n → ℝ) : ℝ :=
  ((sketch ω.1 ω.2 *ᵥ x) ⬝ᵥ (sketch ω.1 ω.2 *ᵥ y)) - (x ⬝ᵥ y)

lemma err_expansion (ω : Omega n t) (x y : Fin n → ℝ) :
    err ω x y = ∑ p : Pair n, (x p.1 * y p.2) * factor ω p.1 p.2 := by
  let S := sketch ω.1 ω.2
  have h : err ω x y = x ⬝ᵥ ((Sᵀ * S - 1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
    rw [Matrix.sub_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_mulVec,
      vecMul_transpose]
    rfl
  rw [h, Fintype.sum_prod_type]
  unfold S
  simp only [dotProduct, mulVec, Finset.mul_sum, factor_formula]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma mixed (x y : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∑ ω : Omega n t, factor ω i j * err ω x y) * t =
      (x i * y j + x j * y i) * Fintype.card (Omega n t) := by
  simp_rw [err_expansion, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  calc
    _ = ∑ p : Pair n, (x p.1 * y p.2) *
      ((∑ ω : Omega n t, factor ω i j * factor ω p.1 p.2) * t) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by
      simp_rw [factor_cov hij, Prod.mk.eta, mul_add, Finset.sum_add_distrib]
      simp [mul_ite, add_mul]

lemma moment_piece (x y : Fin n → ℝ) (p : Pair n) :
    (∑ ω : Omega n t, x p.1 * y p.2 * factor ω p.1 p.2 * err ω x y) * t ≤
      ((x p.1 * y p.2)^2 + ((x p.1 * y p.2)^2 + (x p.2 * y p.1)^2) / 2) *
        Fintype.card (Omega n t) := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [factor]
    positivity
  simp only [mul_assoc (x i * y j), ← Finset.mul_sum]
  rw [mixed _ _ _ _ h]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x i * y j - x j * y i)])
    (Nat.cast_nonneg _)

lemma pair_sq (x y : Fin n → ℝ) :
    (∑ p : Pair n, (x p.1 * y p.2)^2) = sqNorm x * sqNorm y := by
  rw [Fintype.sum_prod_type]
  simp only [sqNorm, mul_pow, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma moment_bound (x y : Fin n → ℝ) :
    (∑ ω : Omega n t, err ω x y ^ 2) * t ≤
      2 * sqNorm x * sqNorm y * Fintype.card (Omega n t) := by
  have hf : ∀ ω : Omega n t, err ω x y ^ 2 =
      ∑ p : Pair n, x p.1 * y p.2 * factor ω p.1 p.2 * err ω x y := by
    intro ω
    rw [← Finset.sum_mul, ← err_expansion, sq]
  simp_rw [hf]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun p _ => moment_piece (t := t) x y p) ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have h' : (∑ p : Pair n, (x p.2 * y p.1)^2) = sqNorm x * sqNorm y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← pair_sq, Fintype.sum_prod_type]
  rw [pair_sq, h']
  exact le_of_eq (by ring)

lemma norm_sq (u : EuclideanSpace ℝ (Fin n)) : ‖u‖ ^ 2 = sqNorm u.ofLp := by
  simp [EuclideanSpace.norm_sq_eq, sqNorm, Real.norm_eq_abs, sq_abs]

lemma column_basis (A : Matrix (Fin n) (Fin d) ℝ) (hr : A.rank = r) :
    ∃ U : Fin r → Fin n → ℝ, (∀ i, sqNorm (U i) = 1) ∧
      ∀ x : Fin d → ℝ, ∃ z : Fin r → ℝ, A *ᵥ x = ∑ i, z i • U i ∧
        sqNorm (A *ᵥ x) = sqNorm z := by
  let L := LinearMap.range (Matrix.toLpLin 2 2 A)
  have hL : Module.finrank ℝ L = r := by
    unfold L
    rw [Matrix.toLpLin_eq_toLin, ← Matrix.rank_eq_finrank_range_toLin, hr]
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hL)
  let V : L →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp L.subtype
  refine ⟨fun i => V (b i), ?_, ?_⟩
  · intro i
    change sqNorm ((b i : L) : EuclideanSpace ℝ (Fin n)).ofLp = 1
    rw [← norm_sq, ← Submodule.coe_norm, b.norm_eq_one, one_pow]
  · intro x
    let y : L := ⟨A *ᵥ x |> WithLp.toLp 2, ⟨WithLp.toLp 2 x, by
      rw [toLpLin_apply]⟩⟩
    refine ⟨(b.repr y).ofLp, ?_, ?_⟩
    · have h := congrArg V (b.sum_repr y)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    · change sqNorm (y : EuclideanSpace ℝ (Fin n)).ofLp = sqNorm (b.repr y).ofLp
      rw [← norm_sq, ← norm_sq, ← Submodule.coe_norm, b.repr.norm_map]

lemma err_sum (ω : Omega n t) (U : Fin r → Fin n → ℝ) (z : Fin r → ℝ) :
    err ω (∑ i, z i • U i) (∑ i, z i • U i) =
      ∑ p : Pair r, z p.1 * z p.2 * err ω (U p.1) (U p.2) := by
  rw [Fintype.sum_prod_type]
  unfold err
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [dotProduct_comm]; ring

def frobError (U : Fin r → Fin n → ℝ) (ω : Omega n t) : ℝ :=
    ∑ p : Pair r, err ω (U p.1) (U p.2) ^ 2

lemma frob_nonneg (U : Fin r → Fin n → ℝ) (ω : Omega n t) : 0 ≤ frobError U ω :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frob_bound (U : Fin r → Fin n → ℝ) (hU : ∀ i, sqNorm (U i) = 1) :
    (∑ ω : Omega n t, frobError U ω) * t ≤
      2 * (r:ℝ)^2 * Fintype.card (Omega n t) := by
  unfold frobError
  rw [Finset.sum_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun p _ => moment_bound (t := t) (U p.1) (U p.2)) ?_
  simp only [hU, mul_one, Finset.sum_const, Finset.card_univ, Pair, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

lemma err_norm (ω : Omega n t) (x : Fin n → ℝ) :
    err ω x x = sqNorm (sketch ω.1 ω.2 *ᵥ x) - sqNorm x := by
  simp only [err, sqNorm, dotProduct, sq]

lemma simultaneous (U : Fin r → Fin n → ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : ∀ x : Fin d → ℝ, ∃ z : Fin r → ℝ, A *ᵥ x = ∑ i, z i • U i ∧
      sqNorm (A *ᵥ x) = sqNorm z)
    (ω : Omega n t) (ε : ℝ) (he : 0 < ε) (hf : frobError U ω ≤ ε^2) (x : Fin d → ℝ) :
    |sqNorm (sketch ω.1 ω.2 *ᵥ (A *ᵥ x)) - sqNorm (A *ᵥ x)| ≤ ε * sqNorm (A *ᵥ x) := by
  obtain ⟨z,hz,hn⟩ := hA x
  rw [← err_norm, hn, hz, err_sum]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Pair r => z p.1 * z p.2) (fun p => err ω (U p.1) (U p.2))
  rw [pair_sq] at hc
  have hs : 0 ≤ sqNorm z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_comm (ε^2), sq (sqNorm z)]
  exact hc.trans (mul_le_mul_of_nonneg_left hf (by positivity))

lemma finite_markov {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (u : ℝ) (hu : 0 < u)
    (s : Set α) (hs : ∀ x, f x ≤ u → x ∈ s)
    (hm : 10 * (∑ x, f x) ≤ u * Fintype.card α) :
    (9:ℝ)/10 ≤ unifProb α s := by
  classical
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (∑ x, if x ∈ s then (1:ℝ) else 0) = Nat.card s := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]
    congr 1
    exact (Fintype.card_subtype (fun x => x ∈ s)).symm
  have hsum : (∑ _x : α, u) ≤ ∑ x, (f x + (if x ∈ s then (1:ℝ) else 0) * u) := by
    apply Finset.sum_le_sum
    intro x _
    split
    · linarith [hf x]
    next hn => linarith [not_le.mp (mt (hs x) hn)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [unifProb, le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hu
  linarith

lemma row_bound (r t : ℕ) (hr : 1 ≤ r) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1/2)
    (h : 20 * ((r : ℝ) / ε)^4 * (Real.log ((r : ℝ) / ε))^2 ≤ t) :
    20 * (r:ℝ)^2 ≤ ε^2 * t := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 2 ≤ (r:ℝ) / ε := (le_div_iff₀ he).mpr (by linarith)
  have hl : 1/2 ≤ Real.log ((r:ℝ) / ε) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hprod : 1 ≤ ((r : ℝ) / ε) * Real.log ((r:ℝ) / ε) := by nlinarith
  have hs : 1 ≤ (((r : ℝ) / ε) * Real.log ((r:ℝ) / ε))^2 := by nlinarith
  have hu : 20 * ((r:ℝ) / ε)^2 ≤ t := by
    refine le_trans ?_ h
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ((r:ℝ) / ε))]
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hu
  rwa [mul_comm (ε^2)]

lemma sparse_embedding (A : Matrix (Fin n) (Fin d) ℝ) (ha : A.rank = r)
    (hr : 1 ≤ r) (ε : ℝ) (he : 0 < ε) (ht : 20 * (r:ℝ)^2 ≤ ε^2 * t) :
    (9:ℝ)/10 ≤ unifProb (Omega n t)
      {ω | ∀ x : Fin d → ℝ,
        |sqNorm (sketch ω.1 ω.2 *ᵥ (A *ᵥ x)) - sqNorm (A *ᵥ x)| ≤ ε * sqNorm (A *ᵥ x)} := by
  have ht' : 0 < t := by
    by_contra! h
    have h' : (1:ℝ) ≤ r := by exact_mod_cast hr
    rw [show t = 0 by omega, Nat.cast_zero] at ht
    nlinarith
  let _ : Nonempty (Omega n t) := ⟨fun _ => ⟨0,ht'⟩, fun _ => true⟩
  obtain ⟨U,hU,hs⟩ := column_basis A ha
  refine finite_markov (frobError U) (frob_nonneg U) (ε^2) (by positivity) _
    (fun ω hω => simultaneous U A hs ω ε he hω) ?_
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) by positivity)
  linarith [frob_bound (t := t) U hU,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (Fintype.card (Omega n t)))]

end SparseProof

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d r t : ℕ) (A : Matrix (Fin n) (Fin d) ℝ),
        A.rank = r → 1 ≤ r →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          C * ((r : ℝ) / ε) ^ 4 *
            (Real.log ((r : ℝ) / ε)) ^ 2 ≤ (t : ℝ) →
          (9 : ℝ) / 10 ≤ unifProb (Omega n t)
            {ω | ∀ x : Fin d → ℝ,
              |sqNorm (sketch ω.1 ω.2 *ᵥ (A *ᵥ x)) - sqNorm (A *ᵥ x)| ≤
                ε * sqNorm (A *ᵥ x)} := by
  refine ⟨20, by norm_num, ?_⟩
  intro n d r t A ha hr ε he he1 h
  exact SparseProof.sparse_embedding A ha hr ε he (SparseProof.row_bound r t hr ε he he1 h)

end
