-- Prove2me | solution 1 for ArgmaxDeFinetti.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:25:58.241303+00:00
-- url     : https://prove2.me/submissions/5f4e1a42-3f01-4976-a260-6c4eb3ffdfcd

import Mathlib
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_68.hex_fd.Def_ArgmaxDeFinetti_IsSym
import Definitions.hex_44.hex_24.Def_ArgmaxDeFinetti_etaU
import Definitions.hex_5d.hex_5d.Def_ArgmaxDeFinetti_InSym2Perp

set_option autoImplicit false

open Matrix

namespace ArgmaxDeFinetti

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

/-- Precomposition with a permutation, as an equivalence of index tuples. -/
def precomp {N d : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → Fin d) ≃ (Fin N → Fin d) where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by funext k; simp
  right_inv a := by funext k; simp

lemma tensorPow_sym {N d : ℕ} (u : Fin d → ℂ) (π : Equiv.Perm (Fin N)) (x : Fin N → Fin d) :
    tensorPow u N (x ∘ π) = tensorPow u N x :=
  Equiv.prod_comp π (fun k => u (x k))

lemma exists_perm_01 {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin N), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  set z : Fin N := ⟨0, by omega⟩
  set o : Fin N := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  set τ := Equiv.swap z i
  have hτo : τ o ≠ i := by
    intro h
    have : o = τ.symm i := by rw [← h]; simp
    rw [Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact hzo this.symm
  refine ⟨Equiv.swap (τ o) j * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, show τ z = i from Equiv.swap_apply_left z i,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hτo) hij]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma vinner_add_right {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    vinner x (y + z) = vinner x y + vinner x z := by
  simp [vinner, mul_add, Finset.sum_add_distrib]

lemma vinner_smul_right {ι : Type} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    vinner x (c • y) = c * vinner x y := by
  simp only [vinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_append {m d : ℕ} (f : (Fin (2 + m) → Fin d) → ℂ) :
    ∑ a, f a = ∑ a2 : Fin 2 → Fin d, ∑ c : Fin m → Fin d, f (Fin.append a2 c) := by
  let e : (Fin 2 → Fin d) × (Fin m → Fin d) ≃ (Fin (2 + m) → Fin d) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun a => (fun i => a (Fin.castAdd m i), fun j => a (Fin.natAdd 2 j))
      left_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun a => Fin.append_castAdd_natAdd }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

lemma tensorPow_append {m d : ℕ} (u : Fin d → ℂ) (a2 : Fin 2 → Fin d) (c : Fin m → Fin d) :
    tensorPow u (2 + m) (Fin.append a2 c) = tensorPow u 2 a2 * ∏ k, u (c k) := by
  unfold tensorPow
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma vinner_comm_star {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    vinner x y = star (vinner y x) := by
  simp only [vinner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vinner_self {ι : Type} [Fintype ι] (w : ι → ℂ) :
    vinner w w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  unfold vinner
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']
  rfl

lemma vinner_add_left {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    vinner (x + y) z = vinner x z + vinner y z := by
  simp [vinner, add_mul, Finset.sum_add_distrib]

lemma vinner_smul_left {ι : Type} [Fintype ι] (a : ℂ) (x y : ι → ℂ) :
    vinner (a • x) y = star a * vinner x y := by
  unfold vinner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma vnorm_sq {ι : Type} [Fintype ι] (w : ι → ℂ) : vnorm w ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  unfold vnorm
  rw [Real.sq_sqrt (by positivity)]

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

lemma tensorPow_smul {n d : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    tensorPow (c • v) n = c ^ n • tensorPow v n := by
  funext i
  simp only [tensorPow, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The coefficient of `t̄^{|S|}` in `⟨(u + t w)^{⊗N}, ψ⟩`. -/
def G {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) (S : Finset (Fin N)) : ℂ :=
  ∑ x, star (∏ k, if k ∈ S then w (x k) else u (x k)) * ψ x

lemma expand {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) (t : ℂ) :
    vinner (tensorPow (u + t • w) N) ψ =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, star t ^ S.card * G u w ψ S := by
  classical
  have hx : ∀ x : Fin N → Fin d, tensorPow (u + t • w) N x =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        t ^ S.card * ∏ k, (if k ∈ S then w (x k) else u (x k)) := by
    intro x
    unfold tensorPow
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_congr rfl (fun k _ => add_comm (u (x k)) (t * w (x k))), Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    ext k; simp
  unfold vinner G
  simp only [hx, star_sum, star_mul', star_pow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  ring

lemma G_perm {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) (hψ : IsSym ψ)
    (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    G u w ψ (S.map σ.toEmbedding) = G u w ψ S := by
  classical
  rw [isSym_iff] at hψ
  unfold G
  rw [← (precomp (d := d) σ.symm).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [precomp, Equiv.coe_fn_mk, hψ]
  congr 2
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Function.comp]

lemma G_card {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) (hψ : IsSym ψ)
    (S T : Finset (Fin N)) (h : S.card = T.card) : G u w ψ S = G u w ψ T := by
  classical
  have hc : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by simpa using h
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq hc
  have hmap : S.map e.extendSubtype.toEmbedding = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact e.extendSubtype_mem x hx
    · simp [h]
  rw [← hmap, G_perm u w ψ hψ]

lemma sum_fin2 {d : ℕ} (F : (Fin 2 → Fin d) → ℂ) :
    ∑ a, F a = ∑ x, ∑ y, F ![x, y] := by
  rw [← (piFinTwoEquiv fun _ => Fin d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1

/-- The first `k` sites. -/
def T (N k : ℕ) : Finset (Fin N) := Finset.univ.filter fun i => i.val < k

lemma card_T {N k : ℕ} (h : k ≤ N) : (T N k).card = k := by
  unfold T
  rw [Fin.card_filter_val_lt]
  omega

lemma expand_card {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) (hψ : IsSym ψ) (t : ℂ) :
    vinner (tensorPow (u + t • w) N) ψ =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℂ) * (star t ^ k * G u w ψ (T N k)) := by
  rw [expand]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      star t ^ S.card * G u w ψ S = star t ^ S.card * G u w ψ (T N S.card) := by
    intro S _
    rw [G_card u w ψ hψ S (T N S.card)]
    rw [card_T (by simpa using S.card_le_univ)]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_powerset_apply_card (fun k => star t ^ k * G u w ψ (T N k))]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma G_T0 {N d : ℕ} (u w : Fin d → ℂ) (ψ : Vec N d) :
    G u w ψ (T N 0) = vinner (tensorPow u N) ψ := by
  unfold G T vinner tensorPow
  simp

lemma G_T1 {m d : ℕ} (u w : Fin d → ℂ) (ψ : Vec (2 + m) d) :
    G u w ψ (T (2 + m) 1) = ∑ a : Fin 2 → Fin d, star (w (a 0) * u (a 1)) * etaU u ψ a := by
  unfold G etaU
  rw [sum_append]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_add]
  have hn : ∀ j : Fin m, ¬ ((Fin.natAdd 2 j : Fin (2 + m)) ∈ T (2 + m) 1) := by
    intro j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_castAdd]; omega
  have hp0 : (Fin.castAdd m (0 : Fin 2) : Fin (2 + m)) ∈ T (2 + m) 1 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_castAdd]; simp
  have hp1 : ¬ ((Fin.castAdd m (1 : Fin 2) : Fin (2 + m)) ∈ T (2 + m) 1) := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_castAdd]; simp
  simp only [hn, hp0, hp1, if_false, if_true, Fin.append_left, Fin.append_right,
    Fin.prod_univ_two, Finset.prod_const_one, mul_one, star_mul', star_prod]
  ring

lemma G_T2 {m d : ℕ} (u w : Fin d → ℂ) (ψ : Vec (2 + m) d) :
    G u w ψ (T (2 + m) 2) = vinner (tensorPow w 2) (etaU u ψ) := by
  unfold G etaU vinner
  rw [sum_append]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_add]
  have hn : ∀ j : Fin m, ¬ ((Fin.natAdd 2 j : Fin (2 + m)) ∈ T (2 + m) 2) := by
    intro j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_castAdd]; omega
  have hp : ∀ i : Fin 2, ((Fin.castAdd m i : Fin (2 + m)) ∈ T (2 + m) 2) := by
    intro i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_castAdd]; omega
  simp only [hn, hp, if_false, if_true, Fin.append_left, Fin.append_right]
  simp [tensorPow, star_mul', star_prod]
  ring

lemma vnorm_add_perp {d : ℕ} (u w : Fin d → ℂ) (hu : vnorm u = 1) (hw : vinner u w = 0) (t : ℂ) :
    vnorm (u + t • w) ^ 2 = 1 + ‖t‖ ^ 2 * vnorm w ^ 2 := by
  have huu : vinner u u = 1 := by rw [vinner_self, ← vnorm_sq, hu]; simp
  have hwu : vinner w u = 0 := by rw [vinner_comm_star, hw, star_zero]
  have h1 : vinner (u + t • w) (u + t • w) = 1 + star t * t * vinner w w := by
    rw [vinner_add_left, vinner_add_right, vinner_add_right, vinner_smul_left, vinner_smul_left,
      vinner_smul_right, vinner_smul_right, hw, hwu, huu]
    ring
  have hst : star t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl
  rw [vinner_self, vinner_self, ← vnorm_sq, ← vnorm_sq, hst] at h1
  exact_mod_cast h1

lemma norm_le_scale {N d : ℕ} (ψ : Vec N d) (C : ℝ)
    (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v N) ψ‖ ≤ C)
    (v : Fin d → ℂ) (hv : 0 < vnorm v) :
    ‖vinner (tensorPow v N) ψ‖ ≤ C * vnorm v ^ N := by
  set r := vnorm v with hr
  have h1 : vnorm (((r⁻¹ : ℝ) : ℂ) • v) = 1 := by
    rw [vnorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hv,
      inv_mul_cancel₀ hv.ne']
  have h2 := hmax _ h1
  rw [tensorPow_smul, vinner_smul_left, norm_mul, norm_star, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
  linarith

lemma pow_bound (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 ≤ y → y ≤ Y → (1 + y) ^ N ≤ 1 + N * y + K * y ^ 2 := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun y _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨n + K + K * Y, by positivity, fun y hy hyY => ?_⟩
    have h2 := h y hy hyY
    rw [pow_succ]
    push_cast
    have h3 : (1 + y) ^ n * (1 + y) ≤ (1 + n * y + K * y ^ 2) * (1 + y) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : K * y ^ 2 * y ≤ K * y ^ 2 * Y := mul_le_mul_of_nonneg_left hyY (by positivity)
    have h5 : (n : ℝ) * y ^ 2 ≥ 0 := by positivity
    nlinarith

lemma le_of_small {Q M : ℝ} (h : ∀ s : ℝ, 0 < s → s ≤ 1 → Q ≤ s * M) : Q ≤ 0 := by
  by_contra hQ
  have hQ' : 0 < Q := lt_of_not_ge hQ
  have hA : 0 < 2 * (|M| + 1) := by positivity
  set s := min 1 (Q / (2 * (|M| + 1))) with hsdef
  have hs : 0 < s := lt_min one_pos (by positivity)
  have h1 := h s hs (min_le_left _ _)
  have h2 : s * M ≤ s * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) hs.le
  have h3 : s * |M| ≤ Q / (2 * (|M| + 1)) * |M| :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have h4 : Q / (2 * (|M| + 1)) * |M| < Q := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hA]; nlinarith [abs_nonneg M]
  linarith

lemma poly_re (b : ℕ → ℂ) (m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (b 0).re + s * (b 1).re + s ^ 2 * (b 2).re - s ^ 3 * ∑ k ∈ Finset.range m, ‖b (k + 3)‖ ≤
      (∑ k ∈ Finset.range (m + 3), (s : ℂ) ^ k * b k).re := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  set R := ∑ k ∈ Finset.range m, (s : ℂ) ^ (k + 1 + 1 + 1) * b (k + 1 + 1 + 1) with hRdef
  have e2 := norm_sum_le (Finset.range m) (fun k => (s : ℂ) ^ (k + 1 + 1 + 1) * b (k + 1 + 1 + 1))
  have e3 : ∑ k ∈ Finset.range m, ‖(s : ℂ) ^ (k + 1 + 1 + 1) * b (k + 1 + 1 + 1)‖ ≤
      s ^ 3 * ∑ k ∈ Finset.range m, ‖b (k + 3)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc s ^ (k + 1 + 1 + 1) = s ^ 3 * s ^ k := by ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs1) (by positivity)
      _ = s ^ 3 := by ring
  have e4 := Complex.abs_re_le_norm R
  have e5 := neg_abs_le R.re
  have hre : ∀ (k : ℕ) (z : ℂ), ((s : ℂ) ^ k * z).re = s ^ k * z.re := by
    intro k z; rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp only [Complex.add_re, hre]
  simp only [zero_add, pow_zero, one_mul, pow_one]
  rw [← hRdef] at e2
  have hb2 : s ^ (1 + 1) * (b (1 + 1)).re = s ^ 2 * (b 2).re := rfl
  linarith

lemma f_expand {m d : ℕ} (ψ : Vec (2 + m) d) (hψ : IsSym ψ) (u w : Fin d → ℂ) (α : ℂ) (s : ℝ) :
    vinner (tensorPow (u + ((s : ℂ) * α) • w) (2 + m)) ψ =
      ∑ k ∈ Finset.range (m + 3), (s : ℂ) ^ k *
        (((2 + m).choose k : ℂ) * (star α ^ k * G u w ψ (T (2 + m) k))) := by
  rw [expand_card u w ψ hψ]
  have h3 : 2 + m + 1 = m + 3 := by omega
  rw [h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : star (s : ℂ) = s := Complex.conj_ofReal s
  rw [star_mul', hs]
  ring

lemma f_upper {m d : ℕ} (ψ : Vec (2 + m) d) (u : Fin d → ℂ) (hu : vnorm u = 1) (c : ℝ)
    (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ c)
    (w : Fin d → ℂ) (hw : vinner u w = 0) (t : ℂ) (z : ℝ) (hz : 0 ≤ z)
    (hb : (1 + ‖t‖ ^ 2 * vnorm w ^ 2) ^ (2 + m) ≤ (1 + z) ^ 2) :
    (vinner (tensorPow (u + t • w) (2 + m)) ψ).re ≤ c * (1 + z) := by
  have hr := vnorm_add_perp u w hu hw t
  have hnn : 0 ≤ vnorm (u + t • w) := by unfold vnorm; positivity
  have hpos : 0 < vnorm (u + t • w) := by
    have h0 : 0 < vnorm (u + t • w) ^ 2 := by rw [hr]; positivity
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; simp at h0
  have h1 := norm_le_scale ψ c hmax _ hpos
  have h2 : vnorm (u + t • w) ^ (2 + m) ≤ 1 + z := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← pow_mul, mul_comm,
      pow_mul, hr]
    exact hb
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hmax u hu)
  calc _ ≤ ‖vinner (tensorPow (u + t • w) (2 + m)) ψ‖ := Complex.re_le_norm _
    _ ≤ c * vnorm (u + t • w) ^ (2 + m) := h1
    _ ≤ c * (1 + z) := mul_le_mul_of_nonneg_left h2 hc0

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl

lemma neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re := by
  have := Complex.abs_re_le_norm z
  linarith [neg_abs_le z.re]

lemma first_order {m d : ℕ} (ψ : Vec (2 + m) d) (hψ : IsSym ψ) (u : Fin d → ℂ) (hu : vnorm u = 1)
    (c : ℝ) (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ c)
    (hc : vinner (tensorPow u (2 + m)) ψ = c) (w : Fin d → ℂ) (hw : vinner u w = 0) :
    G u w ψ (T (2 + m) 1) = 0 := by
  set g1 := G u w ψ (T (2 + m) 1) with hg1
  let b : ℕ → ℂ := fun k => ((2 + m).choose k : ℂ) * (star g1 ^ k * G u w ψ (T (2 + m) k))
  set K := ∑ k ∈ Finset.range m, ‖b (k + 3)‖
  set Y := ‖g1‖ ^ 2 * vnorm w ^ 2 with hY
  obtain ⟨K2, hK2, hpow⟩ := pow_bound (2 + m) Y (by positivity)
  set B := ((2 + m : ℕ) : ℝ) + K2 * Y with hB
  have hB0 : 0 ≤ B := by positivity
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hmax u hu)
  have hb0 : (b 0).re = c := by
    simp only [b, Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, G_T0, hc,
      Complex.ofReal_re]
  have hb1 : (b 1).re = ((2 + m : ℕ) : ℝ) * ‖g1‖ ^ 2 := by
    simp only [b, Nat.choose_one_right, pow_one, ← hg1, star_mul_self_eq]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ((2 + m : ℕ) : ℝ) * ‖g1‖ ^ 2 ≤ s * (‖b 2‖ + |K| + c * B * Y) := by
    intro s hs0 hs1
    have hl := poly_re b m s hs0.le hs1
    have hfe := f_expand ψ hψ u w g1 s
    rw [← hfe, hb0, hb1] at hl
    have hy0 : 0 ≤ s ^ 2 * Y := by positivity
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    have hyY : s ^ 2 * Y ≤ Y := by
      have := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ Y)
      linarith
    have hu1 := f_upper ψ u hu c hmax w hw ((s : ℂ) * g1) (B * (s ^ 2 * Y)) (by positivity) (by
      have e : ‖(s : ℂ) * g1‖ ^ 2 * vnorm w ^ 2 = s ^ 2 * Y := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hY]; ring
      rw [e]
      have h1 := hpow _ hy0 hyY
      have h2 : K2 * (s ^ 2 * Y) ^ 2 ≤ K2 * Y * (s ^ 2 * Y) := by
        have := mul_le_mul_of_nonneg_left hyY (by positivity : (0 : ℝ) ≤ K2 * (s ^ 2 * Y))
        nlinarith
      have h3 : 0 ≤ (B * (s ^ 2 * Y)) ^ 2 := sq_nonneg _
      nlinarith)
    have h4 := mul_le_mul_of_nonneg_left (neg_norm_le_re (b 2)) (sq_nonneg s)
    rw [mul_neg] at h4
    have h5 : s ^ 3 * K ≤ s ^ 2 * |K| := by
      have e1 : s ^ 3 * K ≤ s ^ 3 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have e2 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
      have e3 : s ^ 3 * |K| ≤ s ^ 2 * |K| := mul_le_mul_of_nonneg_right e2 (abs_nonneg K)
      linarith
    have e6 : s * (s * (‖b 2‖ + |K| + c * B * Y)) =
        s ^ 2 * ‖b 2‖ + s ^ 2 * |K| + c * (B * (s ^ 2 * Y)) := by ring
    have e7 : c * (1 + B * (s ^ 2 * Y)) = c + c * (B * (s ^ 2 * Y)) := by ring
    have h6 : s * (((2 + m : ℕ) : ℝ) * ‖g1‖ ^ 2) ≤ s * (s * (‖b 2‖ + |K| + c * B * Y)) := by
      linarith
    exact le_of_mul_le_mul_left h6 hs0
  have h := le_of_small key
  have hN : (0 : ℝ) < ((2 + m : ℕ) : ℝ) := by positivity
  have hsq : ‖g1‖ ^ 2 ≤ 0 := by
    by_contra hh
    have : 0 < ((2 + m : ℕ) : ℝ) * ‖g1‖ ^ 2 := mul_pos hN (lt_of_not_ge hh)
    linarith
  have : ‖g1‖ = 0 := by nlinarith [norm_nonneg g1]
  exact norm_eq_zero.mp this

lemma phase_exists (g : ℂ) : ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 * g = (‖g‖ : ℂ) := by
  refine ⟨Complex.exp (((-(Complex.arg g / 2) : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_nat_mul]
  have e : ((2 : ℕ) : ℂ) * (((-(Complex.arg g / 2) : ℝ) : ℂ) * Complex.I) =
      -((Complex.arg g : ℂ) * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_neg]
  have hne := Complex.exp_ne_zero ((Complex.arg g : ℂ) * Complex.I)
  rw [inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I g).symm

lemma second_order {m d : ℕ} (ψ : Vec (2 + m) d) (hψ : IsSym ψ) (u : Fin d → ℂ) (hu : vnorm u = 1)
    (c : ℝ) (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ c)
    (hc : vinner (tensorPow u (2 + m)) ψ = c) (w : Fin d → ℂ) (hw : vinner u w = 0)
    (hw1 : vnorm w = 1) (h1 : G u w ψ (T (2 + m) 1) = 0) :
    ‖G u w ψ (T (2 + m) 2)‖ ≤ c / (((2 + m : ℕ) : ℝ) - 1) := by
  set g2 := G u w ψ (T (2 + m) 2) with hg2
  obtain ⟨β, hβ1, hβ⟩ := phase_exists g2
  set α := star β with hα
  have hsa : star α = β := star_star β
  have hα1 : ‖α‖ = 1 := by rw [hα, norm_star, hβ1]
  let b : ℕ → ℂ := fun k => ((2 + m).choose k : ℂ) * (star α ^ k * G u w ψ (T (2 + m) k))
  set K := ∑ k ∈ Finset.range m, ‖b (k + 3)‖
  obtain ⟨K2, hK2, hpow⟩ := pow_bound (2 + m) 1 zero_le_one
  set N : ℝ := ((2 + m : ℕ) : ℝ) with hN
  set C2 : ℝ := N * (N - 1) / 2 with hC2
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hmax u hu)
  have hb0 : (b 0).re = c := by
    simp only [b, Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, G_T0, hc,
      Complex.ofReal_re]
  have hb1 : (b 1).re = 0 := by
    simp only [b, pow_one, h1, mul_zero, Complex.zero_re]
  have hb2 : (b 2).re = C2 * ‖g2‖ := by
    simp only [b, hsa, ← hg2, hβ]
    rw [Nat.cast_choose_two, ← Complex.ofReal_natCast]
    rw [show (((((2 + m : ℕ) : ℝ) : ℂ) * (((2 + m : ℕ) : ℝ) - 1) / 2) * (‖g2‖ : ℂ)) =
      ((C2 * ‖g2‖ : ℝ) : ℂ) by rw [hC2, hN]; push_cast; ring]
    exact Complex.ofReal_re _
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 →
      C2 * ‖g2‖ - c * N / 2 ≤ s * (c * K2 / 2 + |K|) := by
    intro s hs0 hs1
    have hl := poly_re b m s hs0.le hs1
    have hfe := f_expand ψ hψ u w α s
    rw [← hfe, hb0, hb1, hb2] at hl
    have hy0 : 0 ≤ s ^ 2 := by positivity
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    have hu1 := f_upper ψ u hu c hmax w hw ((s : ℂ) * α) (N / 2 * s ^ 2 + K2 / 2 * (s ^ 2) ^ 2)
      (by positivity) (by
        have e : ‖(s : ℂ) * α‖ ^ 2 * vnorm w ^ 2 = s ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hα1, hw1]; ring
        rw [e]
        have h1 := hpow _ hy0 hs2
        nlinarith [sq_nonneg (N / 2 * s ^ 2 + K2 / 2 * (s ^ 2) ^ 2)])
    have h5 : s ^ 3 * K ≤ s ^ 3 * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
    have h6 : c * K2 / 2 * s ^ 4 ≤ c * K2 / 2 * s ^ 3 := by
      have e2 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
      exact mul_le_mul_of_nonneg_left e2 (by positivity)
    have e6 : s ^ 2 * (s * (c * K2 / 2 + |K|)) = c * K2 / 2 * s ^ 3 + s ^ 3 * |K| := by ring
    have e7 : c * (1 + (N / 2 * s ^ 2 + K2 / 2 * (s ^ 2) ^ 2)) =
        c + s ^ 2 * (c * N / 2) + c * K2 / 2 * s ^ 4 := by ring
    have e8 : s ^ 2 * (C2 * ‖g2‖ - c * N / 2) = s ^ 2 * (C2 * ‖g2‖) - s ^ 2 * (c * N / 2) := by ring
    have h7 : s ^ 2 * (C2 * ‖g2‖ - c * N / 2) ≤ s ^ 2 * (s * (c * K2 / 2 + |K|)) := by
      have : (0 : ℝ) + s * 0 = 0 := by ring
      linarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have h := le_of_small key
  have hN1 : 0 < N - 1 := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [le_div_iff₀ hN1]
  have hNp : 0 < N := by linarith
  have : N * ((N - 1) * ‖g2‖) ≤ N * c := by
    have : C2 * ‖g2‖ = N * ((N - 1) * ‖g2‖) / 2 := by rw [hC2]; ring
    linarith
  have := le_of_mul_le_mul_left this hNp
  linarith

def phi {m d : ℕ} (u : Fin d → ℂ) (ψ : Vec (2 + m) d) : Fin d → ℂ :=
  fun x => ∑ y, star (u y) * etaU u ψ ![x, y]

lemma G_T1_eq {m d : ℕ} (u w : Fin d → ℂ) (ψ : Vec (2 + m) d) :
    G u w ψ (T (2 + m) 1) = vinner w (phi u ψ) := by
  rw [G_T1, sum_fin2]
  unfold vinner phi
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
  ring

lemma G_uu {N d : ℕ} (u : Fin d → ℂ) (ψ : Vec N d) (S : Finset (Fin N)) :
    G u u ψ S = vinner (tensorPow u N) ψ := by
  unfold G vinner tensorPow
  simp

lemma etaU_sym {m d : ℕ} (u : Fin d → ℂ) (ψ : Vec (2 + m) d) (hψ : IsSym ψ) :
    IsSym (etaU u ψ) := by
  rw [isSym_iff] at hψ ⊢
  intro π a
  let π' : Equiv.Perm (Fin (2 + m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr π (Equiv.refl (Fin m))).trans finSumFinEquiv)
  unfold etaU
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : Fin.append (a ∘ π) c = Fin.append a c ∘ π' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [π', Fin.append_left]
    · simp [π', Fin.append_right]
  rw [h, hψ]

lemma proj_apply {d : ℕ} (u F : Fin d → ℂ) (hF : ∑ y, star (u y) * F y = 0) (a : Fin d) :
    ∑ y, perpProj u a y * F y = F a := by
  simp only [perpProj, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have : ∑ y, u a * star (u y) * F y = u a * ∑ y, star (u y) * F y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [this, hF, mul_zero, sub_zero]

lemma swap_vec {d : ℕ} (x y : Fin d) : (![y, x] : Fin 2 → Fin d) ∘ Equiv.swap 0 1 = ![x, y] := by
  funext i
  fin_cases i <;> simp

theorem lemma_3_3_main {m d : ℕ} (ψ : Vec (2 + m) d) (hψ : IsSym ψ)
    (u : Fin d → ℂ) (hu : vnorm u = 1)
    (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 →
      ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ ‖vinner (tensorPow u (2 + m)) ψ‖)
    (c : ℝ) (hc : vinner (tensorPow u (2 + m)) ψ = c) (hcpos : 0 < c) :
    InSym2Perp u (etaU u ψ - (c : ℂ) • tensorPow u 2) ∧
      ∀ v : Fin d → ℂ, vinner u v = 0 → vnorm v = 1 →
        ‖vinner (tensorPow v 2) (etaU u ψ - (c : ℂ) • tensorPow u 2)‖ ≤
          c / (((2 + m : ℕ) : ℝ) - 1) := by
  have hmax' : ∀ v : Fin d → ℂ, vnorm v = 1 → ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ c := by
    intro v hv
    have := hmax v hv
    rwa [hc, Complex.norm_real, Real.norm_of_nonneg hcpos.le] at this
  have huu : vinner u u = 1 := by rw [vinner_self, ← vnorm_sq, hu]; simp
  have hup : vinner u (phi u ψ) = c := by
    have := G_T1_eq u u ψ
    rw [G_uu, hc] at this
    exact this.symm
  set w := phi u ψ - (c : ℂ) • u with hwdef
  have hw : vinner u w = 0 := by
    rw [hwdef, sub_eq_add_neg, vinner_add_right, ← neg_smul, vinner_smul_right, hup, huu]; ring
  have hfo := first_order ψ hψ u hu c hmax' hc w hw
  rw [G_T1_eq] at hfo
  have hphi : phi u ψ = w + (c : ℂ) • u := by rw [hwdef]; abel
  have hwu : vinner w u = 0 := by rw [vinner_comm_star, hw, star_zero]
  have hww : vinner w w = 0 := by
    rw [hphi, vinner_add_right, vinner_smul_right, hwu, mul_zero, add_zero] at hfo
    exact hfo
  have hw0 : w = 0 := by
    apply vnorm_eq_zero
    rw [vinner_self, ← vnorm_sq] at hww
    have h2 : vnorm w ^ 2 = 0 := by exact_mod_cast hww
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hphi' : phi u ψ = (c : ℂ) • u := by rw [hphi, hw0, zero_add]
  set ζ := etaU u ψ - (c : ℂ) • tensorPow u 2 with hζ
  have hζsym : IsSym ζ := by
    have h1 := (isSym_iff _).mp (etaU_sym u ψ hψ)
    rw [isSym_iff]
    intro π x
    simp only [hζ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, tensorPow_sym]
  have hζ2 : ∀ x y, ζ ![x, y] = etaU u ψ ![x, y] - c * (u x * u y) := by
    intro x y; simp [hζ, tensorPow, Fin.prod_univ_two]
  have hL : ∀ x, ∑ y, star (u y) * ζ ![x, y] = 0 := by
    intro x
    have h := congrFun hphi' x
    simp only [phi, Pi.smul_apply, smul_eq_mul] at h
    simp only [hζ2, mul_sub, Finset.sum_sub_distrib, h]
    have : ∑ y, star (u y) * ((c : ℂ) * (u x * u y)) = c * u x * vinner u u := by
      unfold vinner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, huu]; ring
  have hL' : ∀ y, ∑ x, star (u x) * ζ ![x, y] = 0 := by
    intro y
    have hs := (isSym_iff _).mp hζsym (Equiv.swap 0 1)
    rw [← hL y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← swap_vec y x, hs]
  have hperp : perp2 u *ᵥ ζ = ζ := by
    funext a
    rw [Matrix.mulVec, dotProduct, sum_fin2]
    simp only [perp2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h3 : ∀ x, ∑ y, perpProj u (a 0) x * perpProj u (a 1) y * ζ ![x, y] =
        perpProj u (a 0) x * ζ ![x, a 1] := by
      intro x
      rw [← proj_apply u (fun y => ζ ![x, y]) (hL x) (a 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun x _ => h3 x,
      proj_apply u (fun x => ζ ![x, a 1]) (hL' (a 1)) (a 0)]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨hζsym, hperp⟩, fun v hv hv1 => ?_⟩
  have hvu : vinner v u = 0 := by rw [vinner_comm_star, hv, star_zero]
  have h1 : G u v ψ (T (2 + m) 1) = 0 := by
    rw [G_T1_eq, hphi', vinner_smul_right, hvu, mul_zero]
  have hso := second_order ψ hψ u hu c hmax' hc v hv hv1 h1
  rw [G_T2] at hso
  have hvv : vinner (tensorPow v 2) (tensorPow u 2) = 0 := by
    unfold vinner tensorPow
    rw [sum_fin2]
    have h4 : ∀ x y, star (∏ k, v ((![x, y] : Fin 2 → Fin d) k)) * ∏ k, u ((![x, y] : Fin 2 → Fin d) k) =
        (star (v x) * u x) * (star (v y) * u y) := by
      intro x y; simp [Fin.prod_univ_two]; ring
    simp only [h4]
    rw [← Finset.sum_mul_sum]
    have h5 : ∑ x, star (v x) * u x = 0 := hvu
    rw [h5, zero_mul]
  rw [hζ, sub_eq_add_neg, vinner_add_right, ← neg_smul, vinner_smul_right, hvv, mul_zero, add_zero]
  exact hso

end ArgmaxDeFinetti

open ArgmaxDeFinetti in
theorem solution {m d : ℕ} (ψ : Vec (2 + m) d) (hψ : IsSym ψ) (hψn : vnorm ψ = 1)
    (u : Fin d → ℂ) (hu : vnorm u = 1)
    (hmax : ∀ v : Fin d → ℂ, vnorm v = 1 →
      ‖vinner (tensorPow v (2 + m)) ψ‖ ≤ ‖vinner (tensorPow u (2 + m)) ψ‖)
    (c : ℝ) (hc : vinner (tensorPow u (2 + m)) ψ = c) (hcpos : 0 < c) :
    InSym2Perp u (etaU u ψ - (c : ℂ) • tensorPow u 2) ∧
      ∀ v : Fin d → ℂ, vinner u v = 0 → vnorm v = 1 →
        ‖vinner (tensorPow v 2) (etaU u ψ - (c : ℂ) • tensorPow u 2)‖ ≤ c / (((2 + m : ℕ) : ℝ) - 1) :=
  lemma_3_3_main ψ hψ u hu hmax c hc hcpos

#print axioms solution
