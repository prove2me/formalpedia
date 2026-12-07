-- Prove2me | solution 1 for ArgmaxDeFinetti.eq_3_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:00:43.647067+00:00
-- url     : https://prove2.me/submissions/60d2b9de-43d4-4908-80b5-933ab87c7c80

import Mathlib
import Definitions.hex_68.hex_fd.Def_ArgmaxDeFinetti_IsSym
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm

set_option autoImplicit false

open Matrix

namespace ArgmaxDeFinetti

open MvPolynomial

lemma permOp_mulVec {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : Vec n d) (x : Fin n → Fin d) :
    (OptimalSpectrum.Entangled.permOp (ι := Fin d) π *ᵥ ψ) x = ψ (x ∘ π) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x ∘ π)]
  · have : (x ∘ π) ∘ π.symm = x := by funext k; simp
    simp [OptimalSpectrum.Entangled.permOp, this]
  · intro y _ hy
    simp only [OptimalSpectrum.Entangled.permOp, of_apply]
    rw [if_neg, zero_mul]
    rintro rfl
    apply hy
    funext k
    simp
  · simp

lemma isSym_iff {n d : ℕ} (ψ : Vec n d) :
    IsSym ψ ↔ ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Fin d), ψ (x ∘ π) = ψ x := by
  unfold IsSym
  constructor
  · intro h π x
    rw [← permOp_mulVec π ψ x, h π]
  · intro h π
    funext x
    rw [permOp_mulVec, h]

/-- The symmetric tensors, as a submodule. -/
def symSub (n d : ℕ) : Submodule ℂ (Vec n d) where
  carrier := {ψ | ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Fin d), ψ (x ∘ π) = ψ x}
  add_mem' := by
    intro a b ha hb π x
    simp only [Pi.add_apply, ha π x, hb π x]
  zero_mem' := by intro π x; rfl
  smul_mem' := by
    intro c a ha π x
    simp only [Pi.smul_apply, ha π x]

lemma tensorPow_mem {n d : ℕ} (u : Fin d → ℂ) : tensorPow u n ∈ symSub n d := by
  intro π x
  exact Equiv.prod_comp π (fun k => u (x k))

lemma card_comp_perm {n d : ℕ} (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) (a : Fin d) :
    (Finset.univ.filter fun j => (x ∘ σ) j ≤ a).card =
      (Finset.univ.filter fun j => x j ≤ a).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun j => if x j ≤ a then 1 else 0)

lemma exists_perm_of_card {n d : ℕ} (x y : Fin n → Fin d)
    (h : ∀ a, (Finset.univ.filter fun j => x j ≤ a).card =
      (Finset.univ.filter fun j => y j ≤ a).card) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = y := by
  have hx := Tuple.monotone_sort x
  have hy := Tuple.monotone_sort y
  have hc : ∀ a, (Finset.univ.filter fun j => (x ∘ Tuple.sort x) j ≤ a).card =
      (Finset.univ.filter fun j => (y ∘ Tuple.sort y) j ≤ a).card := fun a => by
    rw [card_comp_perm, card_comp_perm, h]
  have heq : x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
    funext i
    apply le_antisymm
    · have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i)
        (a := (y ∘ Tuple.sort y) i) hy).2 le_rfl
      rw [← hc] at h1
      exact (Tuple.lt_card_le_iff_apply_le_of_monotone hx).1 h1
    · have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i)
        (a := (x ∘ Tuple.sort x) i) hx).2 le_rfl
      rw [hc] at h1
      exact (Tuple.lt_card_le_iff_apply_le_of_monotone hy).1 h1
  refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, ?_⟩
  funext k
  have := congrFun heq ((Tuple.sort y)⁻¹ k)
  simpa [Equiv.Perm.mul_apply] using this

/-- The exponent vector of the monomial `∏ₖ X_{x k}`. -/
noncomputable def cnt {n d : ℕ} (x : Fin n → Fin d) : Fin d →₀ ℕ := ∑ k, Finsupp.single (x k) 1

lemma card_le_eq {n d : ℕ} (x : Fin n → Fin d) (a : Fin d) :
    (Finset.univ.filter fun j => x j ≤ a).card =
      ∑ b, if b ≤ a then cnt x b else 0 := by
  simp only [cnt, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.card_filter]
  have : ∀ b : Fin d, (if b ≤ a then ∑ k, (if x k = b then 1 else 0) else 0) =
      ∑ k, (if x k = b then (if b ≤ a then 1 else 0) else 0) := by
    intro b
    split_ifs with hb
    · exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    · exact (Finset.sum_eq_zero fun k _ => by split_ifs <;> rfl).symm
  rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma exists_perm_of_cnt {n d : ℕ} (x y : Fin n → Fin d) (h : cnt x = cnt y) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = y :=
  exists_perm_of_card x y fun a => by rw [card_le_eq, card_le_eq, h]

lemma prod_X_eq_monomial {n d : ℕ} (x : Fin n → Fin d) :
    (∏ k, X (x k) : MvPolynomial (Fin d) ℂ) = monomial (cnt x) 1 := by
  rw [cnt, monomial_sum_one]
  rfl

theorem span_iff {n d : ℕ} (ψ : Vec n d) :
    ψ ∈ Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ↔ IsSym ψ := by
  classical
  rw [isSym_iff]
  constructor
  · intro hψ
    have hle : Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ≤ symSub n d :=
      Submodule.span_le.2 (by rintro _ ⟨u, rfl⟩; exact tensorPow_mem u)
    exact hle hψ
  · intro hsym
    by_contra hnot
    obtain ⟨f, hfψ, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hf0 : ∀ u : Fin d → ℂ, f (tensorPow u n) = 0 := by
      intro u
      have : f (tensorPow u n) ∈ (Submodule.span ℂ
          (Set.range (fun u : Fin d → ℂ => tensorPow u n))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨u, rfl⟩)
      rw [hfW] at this
      exact (Submodule.mem_bot ℂ).1 this
    let c : (Fin n → Fin d) → ℂ := fun x => f (fun j => if x = j then 1 else 0)
    have hfv : ∀ v : Vec n d, f v = ∑ x, v x * c x := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, c]
    let Q : MvPolynomial (Fin d) ℂ := ∑ x, C (c x) * ∏ k, X (x k)
    have hQ : Q = 0 := by
      apply MvPolynomial.funext
      intro u
      have := hf0 u
      rw [hfv] at this
      simp only [Q, map_sum, map_mul, eval_C, map_prod, eval_X, map_zero]
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [tensorPow]
      ring
    have hcoef : ∀ m : Fin d →₀ ℕ,
        ∑ x ∈ Finset.univ.filter (fun x => cnt x = m), c x = 0 := by
      intro m
      have := congrArg (coeff m) hQ
      simp only [Q, coeff_sum, prod_X_eq_monomial, coeff_C_mul, coeff_monomial, coeff_zero,
        mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_filter]
      exact this
    apply hfψ
    rw [hfv]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := Finset.univ.image cnt)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 hm
    have hconst : ∀ x ∈ Finset.univ.filter (fun x => cnt x = m), ψ x * c x = ψ x0 * c x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨π, hπ⟩ := exists_perm_of_cnt x0 x (hx0.trans hx.2.symm)
      rw [← hπ, hsym]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hcoef m, mul_zero]


lemma vnorm_smul {ι : Type} [Fintype ι] (a : ℂ) (w : ι → ℂ) : vnorm (a • w) = ‖a‖ * vnorm w := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma vnorm_eq_zero {ι : Type} [Fintype ι] (w : ι → ℂ) (h : vnorm w = 0) : w = 0 := by
  unfold vnorm at h
  rw [Real.sqrt_eq_zero (by positivity), Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h
  funext i
  have := h i (Finset.mem_univ i)
  simpa using this

lemma vinner_smul_left {ι : Type} [Fintype ι] (a : ℂ) (x y : ι → ℂ) :
    vinner (a • x) y = star a * vinner x y := by
  unfold vinner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma tensorPow_smul {n d : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    tensorPow (c • v) n = c ^ n • tensorPow v n := by
  funext i
  simp only [tensorPow, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The vectors orthogonal to `ψ` (in the first slot) form a submodule. -/
def orthSub {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {φ | vinner φ ψ = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, vinner, Pi.add_apply, star_add, add_mul,
      Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp [vinner]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [vinner_smul_left, ha, mul_zero]

theorem eq36 (n d : ℕ) (hn : 2 ≤ n) (ψ : Vec n d) (hψ : IsSym ψ) (hψn : vnorm ψ = 1) :
    ∃ u : Fin d → ℂ, vnorm u = 1 ∧
      (∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v n) ψ‖ ≤ ‖vinner (tensorPow u n) ψ‖) ∧
      ∃ c : ℝ, 0 < c ∧ vinner (tensorPow u n) ψ = c := by
  classical
  set S : Set (Fin d → ℂ) := {v | vnorm v = 1} with hS
  have hvc : Continuous (fun v : Fin d → ℂ => vnorm v) := by unfold vnorm; fun_prop
  have hgc : Continuous (fun v : Fin d → ℂ => ‖vinner (tensorPow v n) ψ‖) := by
    unfold vinner tensorPow; fun_prop
  -- `d ≥ 1`
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      subst h
      have : (Finset.univ : Finset (Fin n → Fin 0)) = ∅ := by
        rw [Finset.univ_eq_empty_iff]
        exact ⟨fun f => (f ⟨0, by omega⟩).elim0⟩
      simp [vnorm, this] at hψn
    · exact h
  have hne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
    simp only [hS, Set.mem_ofPred_eq, vnorm]
    rw [Finset.sum_eq_single ⟨0, hd⟩ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hcpt : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hvc continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hv' : ∑ j, ‖v j‖ ^ 2 = 1 := by
      have := hv; simp only [hS, Set.mem_ofPred_eq, vnorm] at this
      rwa [Real.sqrt_eq_one] at this
    have hi : ‖v i‖ ^ 2 ≤ 1 := by
      rw [← hv']
      exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (v i)]
  obtain ⟨u, hu, hmax⟩ := hcpt.exists_isMaxOn hne hgc.continuousOn
  set z := vinner (tensorPow u n) ψ with hz
  -- the maximum is nonzero
  have hz0 : z ≠ 0 := by
    intro hz0
    have hall : ∀ v : Fin d → ℂ, vnorm v = 1 → vinner (tensorPow v n) ψ = 0 := by
      intro v hv
      have := hmax hv
      simp only [Set.mem_ofPred_eq] at this
      rw [← hz, hz0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    have hsp : Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ≤ orthSub ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      show vinner (tensorPow w n) ψ = 0
      by_cases hw : vnorm w = 0
      · rw [vnorm_eq_zero w hw]
        have : tensorPow (0 : Fin d → ℂ) n = 0 := by
          funext i
          simp only [tensorPow, Pi.zero_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
        rw [this]
        simp [vinner]
      · have hpos : 0 < vnorm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)
        have hw1 : vnorm (((vnorm w)⁻¹ : ℝ) • w) = 1 := by
          rw [show (((vnorm w)⁻¹ : ℝ) • w) = (((vnorm w)⁻¹ : ℝ) : ℂ) • w from rfl, vnorm_smul]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
            inv_mul_cancel₀ hpos.ne']
        have hwe : w = ((vnorm w : ℝ) : ℂ) • ((((vnorm w)⁻¹ : ℝ) : ℂ) • w) := by
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
            one_smul]
        rw [hwe, tensorPow_smul, vinner_smul_left]
        have := hall _ hw1
        rw [show (((vnorm w)⁻¹ : ℝ) • w) = (((vnorm w)⁻¹ : ℝ) : ℂ) • w from rfl] at this
        rw [this, mul_zero]
    have hψmem := hsp ((span_iff ψ).2 hψ)
    have h0 : vinner ψ ψ = 0 := hψmem
    have h1 : (vinner ψ ψ) = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      unfold vinner
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.conj_mul']
      rfl
    have h2 : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
      have := hψn; unfold vnorm at this; rwa [Real.sqrt_eq_one] at this
    rw [h1, h2] at h0
    exact one_ne_zero (Complex.ofReal_eq_zero.1 h0)
  -- phase adjustment
  set θ := Complex.arg z
  set ω : ℂ := Complex.exp (((θ / n : ℝ) : ℂ) * Complex.I)
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hωn : ω ^ n = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  have hstar : star (ω ^ n) * z = (‖z‖ : ℂ) := by
    rw [hωn]
    have hz' := Complex.norm_mul_exp_arg_mul_I z
    conv_lhs => rw [← hz']
    rw [show star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]]
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨ω • u, ?_, fun v hv => ?_, ‖z‖, norm_pos_iff.2 hz0, ?_⟩
  · rw [vnorm_smul, hω, one_mul]; exact hu
  · rw [tensorPow_smul, vinner_smul_left, ← hz, hstar, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _)]
    exact hmax hv
  · rw [tensorPow_smul, vinner_smul_left, ← hz, hstar]

end ArgmaxDeFinetti

open ArgmaxDeFinetti in
theorem solution (n d : ℕ) (hn : 2 ≤ n) (ψ : Vec n d) (hψ : IsSym ψ) (hψn : vnorm ψ = 1) :
    ∃ u : Fin d → ℂ, vnorm u = 1 ∧
      (∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v n) ψ‖ ≤ ‖vinner (tensorPow u n) ψ‖) ∧
      ∃ c : ℝ, 0 < c ∧ vinner (tensorPow u n) ψ = c :=
  eq36 n d hn ψ hψ hψn

#print axioms solution
