-- Prove2me | solution 1 for MarkovGap.matGap_le_bottleneck_ratio
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:08:42.329432+00:00
-- url     : https://prove2.me/submissions/2e4be0bc-5334-4e00-96df-7a8aa29e64de

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies

open Matrix

namespace MGapAux

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma dirichlet (Lr : κ → κ → ℝ) (π : κ → ℝ) (hrow : ∀ i, ∑ j, Lr i j = 0)
    (hrev : ∀ i j, π i * Lr i j = π j * Lr j i) (f : κ → ℝ) :
    ∑ i, π i * f i * ∑ j, Lr i j * f j =
      -(1 / 2) * ∑ i, ∑ j, π i * Lr i j * (f i - f j) ^ 2 := by
  have h1 : ∀ i, ∑ j, Lr i j * f j = ∑ j, Lr i j * (f j - f i) := by
    intro i
    have : ∑ j, Lr i j * f i = 0 := by rw [← Finset.sum_mul, hrow i, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_zero]
  have hL : ∑ i, π i * f i * ∑ j, Lr i j * f j =
      ∑ i, ∑ j, π i * Lr i j * (f i * (f j - f i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hswap : ∑ i, ∑ j, π i * Lr i j * (f j * (f i - f j)) =
      ∑ i, ∑ j, π i * Lr i j * (f i * (f j - f i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hrev b a]
  have hsq : ∀ i j, π i * Lr i j * (f i - f j) ^ 2 =
      -(π i * Lr i j * (f i * (f j - f i))) - π i * Lr i j * (f j * (f i - f j)) := by
    intros; ring
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hL, hswap]
  ring

lemma ker_const (Lr : κ → κ → ℝ) (π : κ → ℝ) (hrow : ∀ i, ∑ j, Lr i j = 0)
    (hrev : ∀ i j, π i * Lr i j = π j * Lr j i) (hoff : ∀ i j, i ≠ j → 0 ≤ Lr i j)
    (hpos : ∀ i, 0 < π i) (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Lr a b) i j)
    (f : κ → ℝ) (hf : ∀ i, ∑ j, Lr i j * f j = 0) : ∀ i j, f i = f j := by
  have hD := dirichlet Lr π hrow hrev f
  simp only [hf, mul_zero, Finset.sum_const_zero] at hD
  have hnn : ∀ i j, 0 ≤ π i * Lr i j * (f i - f j) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (hpos i).le (hoff i j hij)) (sq_nonneg _)
  have hsum0 : ∑ i, ∑ j, π i * Lr i j * (f i - f j) ^ 2 = 0 := by linarith
  have hterm : ∀ i j, π i * Lr i j * (f i - f j) ^ 2 = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => hnn i j)).1 hsum0 i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 h1 j (Finset.mem_univ _)
  have hedge : ∀ a b, 0 < Lr a b → f a = f b := by
    intro a b hab
    have := hterm a b
    have hp : π a * Lr a b ≠ 0 := (mul_pos (hpos a) hab).ne'
    have : (f a - f b) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hp
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  intro i j
  induction hirr i j with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)


/-- spectral core: symmetric real matrix, vector ψ orthogonal to its kernel. -/
lemma exists_eig (M : Matrix κ κ ℝ) (hM : M.IsHermitian) (ψ : κ → ℝ) (r : ℝ)
    (hker : ∀ k, hM.eigenvalues k = 0 → ∑ i, hM.eigenvectorUnitary i k * ψ i = 0)
    (hψ : 0 < ∑ i, ψ i * ψ i)
    (hquad : -(∑ i, ψ i * (M *ᵥ ψ) i) ≤ r * ∑ i, ψ i * ψ i) :
    ∃ k, hM.eigenvalues k ≠ 0 ∧ -hM.eigenvalues k ≤ r := by
  set U : Matrix κ κ ℝ := (hM.eigenvectorUnitary : Matrix κ κ ℝ) with hUdef
  set ev := hM.eigenvalues
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hM.eigenvectorUnitary.2
  have hstar : ∀ k j, (star U) k j = U j k := by
    intro k j; simp [Matrix.star_apply]
  set c : κ → ℝ := fun k => ∑ i, U i k * ψ i with hc
  have hcU : star U *ᵥ ψ = c := by
    funext k; simp only [mulVec, dotProduct, hstar, hc]
  have hrec : U *ᵥ c = ψ := by rw [← hcU, mulVec_mulVec, hUU, one_mulVec]
  have hrec' : ∀ i, ψ i = ∑ k, U i k * c k := by
    intro i; rw [← hrec]; rfl
  have hMU : ∀ i k, (M * U) i k = ev k * U i k := by
    intro i k
    have h := congrFun (hM.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, hUdef, mul_comm] using h
  have hnorm : ∑ i, ψ i * ψ i = ∑ k, c k * c k := by
    calc ∑ i, ψ i * ψ i = ∑ i, ψ i * ∑ k, U i k * c k := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [← hrec' i]
      _ = ∑ k, c k * ∑ i, U i k * ψ i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_; ring
      _ = ∑ k, c k * c k := rfl
  have hMψ : ∀ i, (M *ᵥ ψ) i = ∑ k, ev k * U i k * c k := by
    intro i
    rw [← hrec, mulVec_mulVec]
    simp only [mulVec, dotProduct, hMU]
  have hq : ∑ i, ψ i * (M *ᵥ ψ) i = ∑ k, ev k * (c k * c k) := by
    simp_rw [hMψ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : c k = ∑ i, U i k * ψ i := rfl
    conv_rhs => rw [this, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ∑ k, c k * c k := hnorm ▸ hψ
  obtain ⟨k0, -, hk0⟩ : ∃ k ∈ Finset.univ, c k * c k ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero h] at hpos; exact lt_irrefl _ hpos
  have hlt : ∑ k, r * (c k * c k) < ∑ k, -ev k * (c k * c k) := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases he : ev k = 0
      · have := hker k he; simp [hc] at this ⊢; simp [this, he]
      · exact mul_le_mul_of_nonneg_right (hcon k he).le (mul_self_nonneg _)
    · refine ⟨k0, Finset.mem_univ _, ?_⟩
      have he : ev k0 ≠ 0 := by
        intro he; apply hk0; have := hker k0 he; simp only [hc] at this ⊢; simp [this]
      exact mul_lt_mul_of_pos_right (hcon k0 he) (lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hk0))
  rw [← Finset.mul_sum, ← hnorm] at hlt
  have : ∑ k, -ev k * (c k * c k) = -(∑ i, ψ i * (M *ᵥ ψ) i) := by
    rw [hq, ← Finset.sum_neg_distrib]; simp [neg_mul]
  linarith

end MGapAux

open MGapAux in
theorem solution {κ : Type} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℂ) (π : κ → ℝ)
    (hreal : ∀ i j, (L i j).im = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (L i j).re)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * (L i j).re = π j * (L j i).re)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < (L a b).re) i j)
    (S : Finset κ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    DaviesMFHeis.matGap L ≤
      (((∑ i ∈ S, ∑ j ∈ Sᶜ, π i * (L i j).re) /
          ((∑ i ∈ S, π i) * (∑ i ∈ Sᶜ, π i)) : ℝ) : EReal) := by
  set Lr : κ → κ → ℝ := fun i j => (L i j).re with hLr
  have hLc : ∀ i j, L i j = ((Lr i j : ℝ) : ℂ) := fun i j => Complex.ext (by simp [hLr]) (by simp [hreal])
  have hrowr : ∀ i, ∑ j, Lr i j = 0 := by
    intro i; have := congrArg Complex.re (hrow i); simpa [Complex.re_sum, hLr] using this
  set s : κ → ℝ := fun i => Real.sqrt (π i) with hs
  have hspos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hpos i)
  have hss : ∀ i, s i * s i = π i := fun i => Real.mul_self_sqrt (hpos i).le
  set A := ∑ i ∈ S, π i with hA
  set B := ∑ i ∈ Sᶜ, π i with hB
  have hAB : A + B = 1 := by rw [hA, hB, Finset.sum_add_sum_compl]; exact hsum
  have hApos : 0 < A := Finset.sum_pos (fun i _ => hpos i) hS
  have hBpos : 0 < B := Finset.sum_pos (fun i _ => hpos i) hSc
  set Q := ∑ i ∈ S, ∑ j ∈ Sᶜ, π i * Lr i j with hQ
  set r := Q / (A * B) with hr
  -- the symmetrized matrix
  set M : Matrix κ κ ℝ := Matrix.of fun i j => s i * Lr i j / s j with hMdef
  have hM : M.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, hMdef, of_apply]
    have hi := hspos i; have hj := hspos j
    rw [div_eq_div_iff hi.ne' hj.ne']
    have h := hrev i j
    rw [← hss i, ← hss j] at h
    simp only [hLr] at h ⊢
    nlinarith [h]
  -- test vector
  set g : κ → ℝ := fun i => (if i ∈ S then 1 else 0) - A with hg
  set ψ : κ → ℝ := fun i => s i * g i with hψ
  have hMψ : ∀ i, (M *ᵥ ψ) i = s i * ∑ j, Lr i j * g j := by
    intro i
    simp only [mulVec, dotProduct, hMdef, of_apply, hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hspos j).ne'
    field_simp
  have hquad : ∑ i, ψ i * (M *ᵥ ψ) i = ∑ i, π i * g i * ∑ j, Lr i j * g j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hMψ, ← hss i]; simp only [hψ]; ring
  have hind : ∀ i j, (g i - g j) ^ 2 =
      (if i ∈ S then (if j ∈ S then 0 else 1) else (if j ∈ S then 1 else 0)) := by
    intro i j; simp only [hg]; split_ifs <;> ring
  have hcut : ∑ i, ∑ j, π i * Lr i j * (g i - g j) ^ 2 = 2 * Q := by
    simp_rw [hind]
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ i ∈ S, ∑ j, π i * Lr i j *
        (if i ∈ S then (if j ∈ S then (0:ℝ) else 1) else (if j ∈ S then 1 else 0)) = Q := by
      rw [hQ]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_sum_compl S]
      simp only [hi, if_true]
      rw [Finset.sum_eq_zero (fun j hj => by simp [hj])]
      simp only [zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j ∉ S := Finset.mem_compl.1 hj
      simp [this]
    have h2 : ∑ i ∈ Sᶜ, ∑ j, π i * Lr i j *
        (if i ∈ S then (if j ∈ S then (0:ℝ) else 1) else (if j ∈ S then 1 else 0)) = Q := by
      have e : ∀ i ∈ Sᶜ, ∑ j, π i * Lr i j *
          (if i ∈ S then (if j ∈ S then (0:ℝ) else 1) else (if j ∈ S then 1 else 0)) =
          ∑ j ∈ S, π i * Lr i j := by
        intro i hi
        have hi' : i ∉ S := Finset.mem_compl.1 hi
        simp only [hi', if_false]
        rw [← Finset.sum_add_sum_compl S]
        rw [Finset.sum_eq_zero (s := Sᶜ) (fun j hj => by simp [Finset.mem_compl.1 hj])]
        simp only [add_zero]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      rw [Finset.sum_congr rfl e, Finset.sum_comm, hQ]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [hLr]; rw [hrev]
    rw [h1, h2]; ring
  have hEψ : -(∑ i, ψ i * (M *ᵥ ψ) i) = Q := by
    rw [hquad, dirichlet Lr π hrowr (fun i j => hrev i j) g, hcut]; ring
  have hnorm : ∑ i, ψ i * ψ i = A * B := by
    have : ∀ i, ψ i * ψ i = π i * g i ^ 2 := fun i => by simp only [hψ]; rw [← hss i]; ring
    simp_rw [this]
    rw [← Finset.sum_add_sum_compl S]
    have e1 : ∑ i ∈ S, π i * g i ^ 2 = (∑ i ∈ S, π i) * (1 - A) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by simp only [hg, hi, if_true]
    have e2 : ∑ i ∈ Sᶜ, π i * g i ^ 2 = (∑ i ∈ Sᶜ, π i) * A ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [hg, Finset.mem_compl.1 hi, if_false]; ring
    rw [e1, e2]
    change A * (1 - A) ^ 2 + B * A ^ 2 = A * B
    have : 1 - A = B := by rw [← hAB]; ring
    rw [this]; linear_combination (A * B) * hAB
  have hmean : ∑ i, s i * ψ i = 0 := by
    have : ∀ i, s i * ψ i = π i * g i := fun i => by simp only [hψ]; rw [← hss i]; ring
    simp_rw [this, hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
      mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [hA]
  -- kernel orthogonality
  have hker : ∀ k, hM.eigenvalues k = 0 →
      ∑ i, hM.eigenvectorUnitary i k * ψ i = 0 := by
    intro k hk
    set f : κ → ℝ := fun i => hM.eigenvectorUnitary i k / s i with hf
    have hE := hM.mulVec_eigenvectorBasis k
    have hfk : ∀ i, ∑ j, Lr i j * f j = 0 := by
      intro i
      have h := congrFun hE i
      simp only [hk, zero_smul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, hMdef, of_apply] at h
      have : s i * ∑ j, Lr i j * f j = 0 := by
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hf, Matrix.IsHermitian.eigenvectorUnitary_apply]; ring
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (hspos i).ne'
      · exact h0
    have hconst := ker_const Lr π hrowr (fun i j => hrev i j) (fun i j h => hoff i j h) hpos
      hirr f hfk
    obtain ⟨i0⟩ := hS
    have : ∀ i, hM.eigenvectorUnitary i k = f i0 * s i := by
      intro i
      rw [← hconst i i0]; simp only [hf]; field_simp [(hspos i).ne']
    simp_rw [this, mul_assoc, ← Finset.mul_sum, hmean, mul_zero]
  have hψpos : 0 < ∑ i, ψ i * ψ i := by rw [hnorm]; positivity
  have hq' : -(∑ i, ψ i * (M *ᵥ ψ) i) ≤ r * ∑ i, ψ i * ψ i := by
    rw [hEψ, hnorm, hr, div_mul_cancel₀]; positivity
  obtain ⟨k, hk0, hkr⟩ := exists_eig M hM ψ r hker hψpos hq'
  -- lift the eigenvector to L
  set U : Matrix κ κ ℝ := (hM.eigenvectorUnitary : Matrix κ κ ℝ) with hU
  set v : κ → ℂ := fun i => ((U i k / s i : ℝ) : ℂ) with hv
  have hcol : ∃ i, U i k ≠ 0 := by
    by_contra h; push Not at h
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hM.eigenvectorUnitary.2) k) k
    simp [Matrix.mul_apply, Matrix.star_apply, ← hU, h] at h1
  have hv0 : v ≠ 0 := by
    obtain ⟨i, hi⟩ := hcol
    intro h
    have := congrFun h i
    simp only [hv, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact hi (by have := (div_eq_zero_iff.1 this); rcases this with h' | h'
                 · exact h'
                 · exact absurd h' (hspos i).ne')
  have heig : Matrix.toLin' L v = ((hM.eigenvalues k : ℝ) : ℂ) • v := by
    funext i
    have h := congrFun (hM.mulVec_eigenvectorBasis k) i
    simp only [mulVec, dotProduct, hMdef, of_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.toLin'_apply]
    simp only [mulVec, dotProduct, hv, hLc, Pi.smul_apply, smul_eq_mul]
    simp_rw [← Complex.ofReal_mul]
    try rw [← Complex.ofReal_sum]
    try rw [← Complex.ofReal_mul]
    congr 1
    have hsi := (hspos i).ne'
    have : s i * ∑ j, Lr i j * (U j k / s j) = hM.eigenvalues k * U i k := by
      rw [Finset.mul_sum]
      simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, hU] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    field_simp
    have e : ∑ j, Lr i j * U j k / s j = ∑ j, Lr i j * (U j k / s j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e]; linear_combination this
  unfold DaviesMFHeis.matGap DaviesMFHeis.gap DaviesMFHeis.gapOn
  refine sInf_le_of_le ⟨((hM.eigenvalues k : ℝ) : ℂ), ⟨⟨v, Submodule.mem_top, hv0, heig⟩, ?_⟩, rfl⟩ ?_
  · simpa using hk0
  · simp only [Complex.ofReal_re]
    exact EReal.coe_le_coe_iff.2 hkr
