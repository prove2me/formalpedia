-- Prove2me | solution 1 for LindbladShallow.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:56:09.923716+00:00
-- url     : https://prove2.me/submissions/302f7779-36dd-4b62-8873-4fcfeaf2dd11

import Mathlib
import Definitions.hex_4d.hex_af.Def_LindbladShallow_localDecomp
import Theorems.hex_7a.hex_09.Thm_LindbladShallow_lemma_3_6

open scoped Matrix ComplexOrder

open LindbladShallow

namespace TN3

open scoped Matrix.Norms.L2Operator

noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) (v : μ → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

theorem opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

theorem vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

end TN3

namespace T37

open scoped Matrix.Norms.L2Operator

section Glue
variable {P : Params} (I : Instance P) (X : List (Site P))

/-- Glue a local configuration on `X` into the global configuration `σ0`. -/
noncomputable def glue (c : LocBasis P.d0 X.length) (σ0 : Sys I) : Sys I :=
  open Classical in
  fun p => if h : I.sites.get p.1 ∈ X then
    c (⟨X.idxOf (I.sites.get p.1), List.idxOf_lt_length_of_mem h⟩, p.2) else σ0 p

variable {I X}

lemma agreeOff_refl (σ : Sys I) : AgreeOff I X σ σ := fun _ _ _ => rfl

lemma agreeOff_symm {σ τ : Sys I} (h : AgreeOff I X σ τ) : AgreeOff I X τ σ :=
  fun j k hj => (h j k hj).symm

lemma agreeOff_trans {σ τ υ : Sys I} (h1 : AgreeOff I X σ τ) (h2 : AgreeOff I X τ υ) :
    AgreeOff I X σ υ := fun j k hj => (h1 j k hj).trans (h2 j k hj)

lemma glue_agree (c : LocBasis P.d0 X.length) (σ0 : Sys I) : AgreeOff I X (glue I X c σ0) σ0 := by
  intro j k hj
  unfold glue
  exact dif_neg hj

lemma glue_congr (c : LocBasis P.d0 X.length) {σ0 σ1 : Sys I} (h : AgreeOff I X σ0 σ1) :
    glue I X c σ0 = glue I X c σ1 := by
  funext p
  unfold glue
  split_ifs with hp
  · rfl
  · exact h p.1 p.2 hp

variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma locCfg_glue (c : LocBasis P.d0 X.length) (σ0 : Sys I) :
    locCfg I X (glue I X c σ0) = c := by
  funext p
  obtain ⟨i, k⟩ := p
  have hmem : X.get i ∈ I.sites := hXs _ (List.get_mem X i)
  obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hmem
  have hval : ∀ j : Fin I.n, I.sites.get j = X.get i → glue I X c σ0 (j, k) = c (i, k) := by
    intro j hj
    have hjX : I.sites.get j ∈ X := by rw [hj]; exact List.get_mem X i
    simp only [glue, hjX, dif_pos]
    congr 2
    apply Fin.ext
    simp only [hj]
    exact List.get_idxOf hXn i
  unfold locCfg
  by_cases hc : c (i, k) = true
  · rw [hc]
    exact decide_eq_true ⟨j0, hj0, by rw [hval j0 hj0, hc]⟩
  · have hc' : c (i, k) = false := by simpa using hc
    rw [hc']
    apply decide_eq_false
    rintro ⟨j, hj, hj2⟩
    rw [hval j hj, hc'] at hj2
    exact Bool.false_ne_true hj2

lemma glue_locCfg {σ σ0 : Sys I} (h : AgreeOff I X σ σ0) :
    glue I X (locCfg I X σ) σ0 = σ := by
  funext p
  obtain ⟨j, k⟩ := p
  unfold glue
  split_ifs with hj
  · simp only [locCfg]
    have key : ∀ j' : Fin I.n, I.sites.get j' =
        X.get ⟨X.idxOf (I.sites.get j), List.idxOf_lt_length_of_mem hj⟩ → j' = j := by
      intro j' hj'
      rw [List.idxOf_get] at hj'
      exact (hsn.get_inj_iff).mp hj'
    by_cases hs : σ (j, k) = true
    · rw [hs]
      exact decide_eq_true ⟨j, by rw [List.idxOf_get], hs⟩
    · have hs' : σ (j, k) = false := by simpa using hs
      rw [hs']
      apply decide_eq_false
      rintro ⟨j', hj', hj2⟩
      rw [key j' hj'] at hj2
      rw [hs'] at hj2
      exact Bool.false_ne_true hj2
  · exact (h j k hj).symm

open Classical in
/-- Sum over the configurations agreeing with `σ0` off `X`. -/
lemma sum_fiber {M : Type*} [AddCommMonoid M] (σ0 : Sys I) (f : Sys I → M) :
    (∑ σ : Sys I, if AgreeOff I X σ0 σ then f σ else 0) =
      ∑ c : LocBasis P.d0 X.length, f (glue I X c σ0) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun c _ => glue I X c σ0) (fun σ _ => locCfg I X σ) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agreeOff_symm (glue_agree c σ0)
  · intro σ _; exact Finset.mem_univ _
  · intro c _; exact locCfg_glue hXs hXn hsn c σ0
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact glue_locCfg hXs hXn hsn (agreeOff_symm hσ)
  · intro c _; rfl

end Glue


section Lift
variable {P : Params} {I : Instance P} {X : List (Site P)}
variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma liftSysX_mul {α : Type*} [Fintype α] (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A * B) = liftSysX I X A * liftSysX I X B := by
  classical
  ext p q
  have hR : (liftSysX I X A * liftSysX I X B) p q = ∑ a : α, ∑ r1 : Sys I,
      (if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a) else 0) *
        (if AgreeOff I X r1 q.1 then B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hR]
  show (if AgreeOff I X p.1 q.1 then (A * B) (locCfg I X p.1, p.2) (locCfg I X q.1, q.2)
    else 0) = _
  by_cases hpq : AgreeOff I X p.1 q.1
  · rw [if_pos hpq, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ r1 : Sys I, ((if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a)
        else 0) * if AgreeOff I X r1 q.1 then B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0) =
        if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a) *
          B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0 := by
      intro r1
      by_cases h1 : AgreeOff I X p.1 r1
      · have h2 : AgreeOff I X r1 q.1 := agreeOff_trans (agreeOff_symm h1) hpq
        rw [if_pos h1, if_pos h1, if_pos h2]
      · rw [if_neg h1, if_neg h1, zero_mul]
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.1 (fun r1 => A (locCfg I X p.1, p.2) (locCfg I X r1, a) *
      B (locCfg I X r1, a) (locCfg I X q.1, q.2))]
    simp only [locCfg_glue hXs hXn hsn]
  · rw [if_neg hpq]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r1 _ => ?_
    by_cases h1 : AgreeOff I X p.1 r1
    · have h2 : ¬ AgreeOff I X r1 q.1 := fun h2 => hpq (agreeOff_trans h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

omit hXs hXn hsn in
lemma liftSysX_conjTranspose {α : Type*} (A : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    (liftSysX I X A)ᴴ = liftSysX I X Aᴴ := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, liftSysX, Matrix.of_apply]
  by_cases h : AgreeOff I X p.1 q.1
  · rw [if_pos (agreeOff_symm h), if_pos h]
  · rw [if_neg (fun h' => h (agreeOff_symm h')), if_neg h, star_zero]

lemma liftSysX_one {α : Type*} [Fintype α] [DecidableEq α] :
    liftSysX I X (1 : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) = 1 := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos (agreeOff_refl p.1), if_pos rfl, if_pos rfl]
  · rw [if_neg hpq]
    by_cases h : AgreeOff I X p.1 q.1
    · rw [if_pos h, if_neg]
      intro he
      apply hpq
      have h1 : locCfg I X p.1 = locCfg I X q.1 := by
        have := congrArg Prod.fst he; simpa using this
      have h2 : p.2 = q.2 := by
        have := congrArg Prod.snd he; simpa using this
      have e1 := glue_locCfg hXs hXn hsn h
      have e2 := glue_locCfg hXs hXn hsn (agreeOff_refl q.1)
      rw [h1] at e1
      exact Prod.ext (e1.symm.trans e2) h2
    · rw [if_neg h]

lemma liftSysX_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) : liftSysX I X A ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, liftSysX_conjTranspose, ← liftSysX_mul hXs hXn hsn,
    ← Matrix.star_eq_conjTranspose, hA, liftSysX_one hXs hXn hsn]


/-- Canonical representative of the class of `σ` (configurations agreeing off `X`). -/
noncomputable def rep (σ : Sys I) : Sys I := glue I X (fun _ => false) σ

omit hXs hXn hsn in
lemma rep_agree (σ : Sys I) : AgreeOff I X (rep (X := X) σ) σ := glue_agree _ σ

omit hXs hXn hsn in
lemma rep_eq_of {σ τ : Sys I} (h : AgreeOff I X σ τ) : rep (X := X) σ = rep (X := X) τ :=
  glue_congr _ h

omit hXs hXn hsn in
lemma rep_rep (σ : Sys I) : rep (X := X) (rep (X := X) σ) = rep (X := X) σ :=
  rep_eq_of (rep_agree σ)

open Classical in
lemma sum_decomp {M : Type*} [AddCommMonoid M] (g : Sys I → M) :
    ∑ σ : Sys I, g σ = ∑ ρ ∈ Finset.univ.image (rep (X := X)),
      ∑ c : LocBasis P.d0 X.length, g (glue I X c ρ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image (rep (X := X)))
    (g := rep (X := X)) (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨σ1, _, hσ1⟩ := Finset.mem_image.mp hρ
  have hρρ : rep (X := X) ρ = ρ := by rw [← hσ1, rep_rep]
  rw [← sum_fiber hXs hXn hsn ρ g, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← h]; exact rep_agree σ
    · intro h; rw [← rep_eq_of h, hρρ]
  · intro _ _; rfl

/-- Lifting does not increase the operator norm. -/
lemma norm_liftSysX_le {α : Type*} [Fintype α] [DecidableEq α]
    (C : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) :
    ‖liftSysX I X C‖ ≤ ‖C‖ := by
  classical
  refine TN3.opNorm_le_of_vn _ _ (norm_nonneg _) fun v => ?_
  set w : Sys I → (LocBasis P.d0 X.length × α → ℂ) := fun σ x => v (glue I X x.1 σ, x.2) with hw
  have hMv : ∀ p : Sys I × α, (liftSysX I X C *ᵥ v) p = (C *ᵥ w p.1) (locCfg I X p.1, p.2) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, liftSysX, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ q1 : Sys I, (if AgreeOff I X p.1 q1 then C (locCfg I X p.1, p.2) (locCfg I X q1, a)
        else 0) * v (q1, a) = if AgreeOff I X p.1 q1 then
          C (locCfg I X p.1, p.2) (locCfg I X q1, a) * v (q1, a) else 0 := by
      intro q1; split_ifs <;> simp
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.1 (fun q1 => C (locCfg I X p.1, p.2) (locCfg I X q1, a) * v (q1, a))]
    simp only [locCfg_glue hXs hXn hsn, hw]
  have hwg : ∀ (c : LocBasis P.d0 X.length) (ρ : Sys I), w (glue I X c ρ) = w ρ := by
    intro c ρ
    funext x
    simp only [hw]
    rw [glue_congr x.1 (glue_agree c ρ)]
  have key : TN3.vn (liftSysX I X C *ᵥ v) ^ 2 ≤ (‖C‖ * TN3.vn v) ^ 2 := by
    rw [TN3.vn_sq, Fintype.sum_prod_type]
    simp only [hMv]
    rw [sum_decomp hXs hXn hsn]
    simp only [hwg, locCfg_glue hXs hXn hsn]
    have h1 : ∀ ρ, ∑ c : LocBasis P.d0 X.length, ∑ a : α, ‖(C *ᵥ w ρ) (c, a)‖ ^ 2 =
        TN3.vn (C *ᵥ w ρ) ^ 2 := by
      intro ρ; rw [TN3.vn_sq, Fintype.sum_prod_type]
    simp only [h1]
    have h2 : ∀ ρ, TN3.vn (C *ᵥ w ρ) ^ 2 ≤ ‖C‖ ^ 2 * TN3.vn (w ρ) ^ 2 := by
      intro ρ
      have := pow_le_pow_left₀ (TN3.vn_nonneg _) (TN3.vn_mulVec C (w ρ)) 2
      rwa [mul_pow] at this
    refine (Finset.sum_le_sum fun ρ _ => h2 ρ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_pow, TN3.vn_sq v, Fintype.sum_prod_type, sum_decomp hXs hXn hsn]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TN3.vn_sq, Fintype.sum_prod_type]
  exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (norm_nonneg _) (TN3.vn_nonneg _))
    two_ne_zero).mp key

end Lift

end T37

namespace TN3

open scoped Matrix.Norms.L2Operator

theorem dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

theorem star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma vn_eq_zero {κ : Type*} [Fintype κ] (v : κ → ℂ) (h : vn v = 0) : v = 0 := by
  have h2 : ∑ k, ‖v k‖ ^ 2 = 0 := by rw [← vn_sq, h]; ring
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 k
    (Finset.mem_univ k)
  simpa using h3

section Cay
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma vn_le_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : T → ℂ) :
    vn v ≤ vn ((1 + (Complex.I / 2) • A) *ᵥ v) := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  have hNN : Nᴴ * N = 1 + ((1 / 4 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hN, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
    have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [Complex.ext_iff]; norm_num
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I / 2 * -(Complex.I / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [show Complex.I / 2 * -(Complex.I / 2) = -(Complex.I * Complex.I) / 4 by ring,
        Complex.I_mul_I]
      ring
    rw [hI, neg_smul]
    abel
  have h1 : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v +
      ((1 / 4 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hNN, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, smul_eq_mul]
  rw [dot_self, dot_self, dot_self] at h1
  have h2 : vn (N *ᵥ v) ^ 2 = vn v ^ 2 + (1 / 4) * vn (A *ᵥ v) ^ 2 := by
    have := h1
    exact_mod_cast this
  have h3 : vn v ^ 2 ≤ vn (N *ᵥ v) ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (vn (A *ᵥ v))]
  exact (pow_le_pow_iff_left₀ (vn_nonneg v) (vn_nonneg _) two_ne_zero).mp h3

lemma isUnit_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 + (Complex.I / 2) • A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (Complex.I / 2) • A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have h1 := vn_le_cayley_den A hA (v - w)
  rw [h0] at h1
  have h2 : vn (0 : T → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  exact sub_eq_zero.mp (vn_eq_zero _ h3)

lemma isUnit_cayley_den' (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 - (Complex.I / 2) • A).det := by
  have h := isUnit_cayley_den (-A) (by simpa using hA.neg)
  simpa [sub_eq_add_neg] using h

/-- The Cayley transform of a Hermitian matrix is unitary. -/
lemma cayley_unitary (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    cayley A ∈ Matrix.unitaryGroup T ℂ := by
  set B : Matrix T T ℂ := (Complex.I / 2) • A with hB
  set Np : Matrix T T ℂ := 1 + B with hNp
  set Nm : Matrix T T ℂ := 1 - B with hNm
  have hu := isUnit_cayley_den A hA
  have hc : Commute Nm Np :=
    (Commute.one_left (1 + B)).sub_left ((Commute.one_right B).add_right (Commute.refl B))
  have hstar : star Np = Nm := by
    rw [hNp, hNm, hB, star_add, star_one, star_smul, Matrix.star_eq_conjTranspose A, hA.eq]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.ext_iff]; norm_num
    rw [this, neg_smul, ← sub_eq_add_neg]
  have hstar' : star Nm = Np := by rw [← hstar, star_star]
  rw [Matrix.mem_unitaryGroup_iff]
  unfold cayley
  rw [← hNp, ← hNm, star_mul, Matrix.star_eq_conjTranspose Np⁻¹, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.star_eq_conjTranspose, hstar, hstar']
  -- Nm * Np⁻¹ * (Nm⁻¹ * Np) = 1
  have hu' : IsUnit Nm.det := isUnit_cayley_den' A hA
  have hcinv : Commute Np⁻¹ Nm⁻¹ := by
    show Np⁻¹ * Nm⁻¹ = Nm⁻¹ * Np⁻¹
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hc.eq]
  calc Nm * Np⁻¹ * (Nm⁻¹ * Np) = Nm * (Np⁻¹ * Nm⁻¹) * Np := by noncomm_ring
    _ = Nm * (Nm⁻¹ * Np⁻¹) * Np := by rw [hcinv.eq]
    _ = (Nm * Nm⁻¹) * (Np⁻¹ * Np) := by noncomm_ring
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu', Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end Cay

end TN3

namespace T37

open scoped Matrix.Norms.L2Operator

lemma unitary_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) (hM : M ∈ Matrix.unitaryGroup κ ℂ) (e : ι ≃ κ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hM, Matrix.submatrix_one_equiv]

section Lift2
variable {P : Params} {I : Instance P} {X : List (Site P)}

lemma liftSysX_add {α : Type*} (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A + B) = liftSysX I X A + liftSysX I X B := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma liftSysX_sub {α : Type*} (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A - B) = liftSysX I X A - liftSysX I X B := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma liftSysX_smul {α : Type*} (c : ℂ) (A : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (c • A) = c • liftSysX I X A := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The lifted stacked jump map. -/
noncomputable def liftJ {d : ℕ}
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    Matrix (Fin d × Sys I) (Sys I) ℂ :=
  open Classical in
  Matrix.of fun p σ => if AgreeOff I X p.2 σ then J (p.1, locCfg I X p.2) (locCfg I X σ) else 0

lemma gJ_liftJ {d : ℕ} (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    gJ (liftJ (I := I) J) = liftSysX I X (gJ J) := by
  classical
  ext ⟨σ', a⟩ ⟨σ, b⟩
  simp only [gJ, liftSysX, liftJ, Matrix.of_apply]
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => simp [occ]
    | succ k =>
      simp only [occ, Fin.cases_zero, Fin.cases_succ]
      by_cases h : AgreeOff I X σ' σ
      · rw [if_pos (agreeOff_symm h), if_pos h]
      · rw [if_neg (fun h' => h (agreeOff_symm h')), if_neg h, star_zero]
  | succ k =>
    cases b using Fin.cases with
    | zero => simp only [occ, Fin.cases_zero, Fin.cases_succ]
    | succ k' => simp [occ]

lemma gJ_isHermitian' {σ : Type*} {d : ℕ} (J : Matrix (Fin d × σ) σ ℂ) : (gJ J).IsHermitian := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp only [Matrix.conjTranspose_apply, gJ, Matrix.of_apply]
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [occ]

variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma liftSysX_inv {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) (hB : IsUnit B.det) :
    liftSysX I X B⁻¹ = (liftSysX I X B)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← liftSysX_mul hXs hXn hsn, Matrix.mul_nonsing_inv _ hB, liftSysX_one hXs hXn hsn]

lemma liftSysX_cayley {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) (hA : A.IsHermitian) :
    liftSysX I X (cayley A) = cayley (liftSysX I X A) := by
  unfold cayley
  rw [liftSysX_mul hXs hXn hsn, liftSysX_inv hXs hXn hsn _ (TN3.isUnit_cayley_den A hA),
    liftSysX_sub, liftSysX_add, liftSysX_one hXs hXn hsn, liftSysX_smul]

lemma cayleyJ_liftJ {d : ℕ} (h : ℝ)
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    cayleyJ h (liftJ (I := I) J) = liftSysX I X (cayleyJ h J) := by
  unfold cayleyJ
  have hH : (((Real.sqrt h : ℝ) : ℂ) • gJ J).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian' J).eq]
    simp [Complex.conj_ofReal]
  rw [liftSysX_cayley hXs hXn hsn _ hH, liftSysX_smul, gJ_liftJ]

lemma norm_liftJ_le {d : ℕ}
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    ‖liftJ (I := I) J‖ ≤ ‖J‖ := by
  classical
  refine TN3.opNorm_le_of_vn _ _ (norm_nonneg _) fun v => ?_
  set w : Sys I → (LocBasis P.d0 X.length → ℂ) := fun σ c => v (glue I X c σ) with hw
  have hMv : ∀ p : Fin d × Sys I, (liftJ (I := I) J *ᵥ v) p = (J *ᵥ w p.2) (p.1, locCfg I X p.2) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, liftJ, Matrix.of_apply]
    have e : ∀ q1 : Sys I, (if AgreeOff I X p.2 q1 then J (p.1, locCfg I X p.2) (locCfg I X q1)
        else 0) * v q1 = if AgreeOff I X p.2 q1 then
          J (p.1, locCfg I X p.2) (locCfg I X q1) * v q1 else 0 := by
      intro q1; split_ifs <;> simp
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.2 (fun q1 => J (p.1, locCfg I X p.2) (locCfg I X q1) * v q1)]
    simp only [locCfg_glue hXs hXn hsn, hw]
  have hwg : ∀ (c : LocBasis P.d0 X.length) (ρ : Sys I), w (glue I X c ρ) = w ρ := by
    intro c ρ
    funext x
    simp only [hw]
    rw [glue_congr x (glue_agree c ρ)]
  have key : TN3.vn (liftJ (I := I) J *ᵥ v) ^ 2 ≤ (‖J‖ * TN3.vn v) ^ 2 := by
    rw [TN3.vn_sq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hMv]
    rw [sum_decomp hXs hXn hsn]
    simp only [hwg, locCfg_glue hXs hXn hsn]
    have h1 : ∀ ρ, ∑ c : LocBasis P.d0 X.length, ∑ k : Fin d, ‖(J *ᵥ w ρ) (k, c)‖ ^ 2 =
        TN3.vn (J *ᵥ w ρ) ^ 2 := by
      intro ρ; rw [TN3.vn_sq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [h1]
    have h2 : ∀ ρ, TN3.vn (J *ᵥ w ρ) ^ 2 ≤ ‖J‖ ^ 2 * TN3.vn (w ρ) ^ 2 := by
      intro ρ
      have := pow_le_pow_left₀ (TN3.vn_nonneg _) (TN3.vn_mulVec J (w ρ)) 2
      rwa [mul_pow] at this
    refine (Finset.sum_le_sum fun ρ _ => h2 ρ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_pow, TN3.vn_sq v, sum_decomp hXs hXn hsn]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TN3.vn_sq]
  exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (norm_nonneg _) (TN3.vn_nonneg _))
    two_ne_zero).mp key

lemma liftSys_unitary (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) : liftSys I X A ∈ Matrix.unitaryGroup (Sys I) ℂ := by
  classical
  set e1 : LocBasis P.d0 X.length × Unit ≃ LocBasis P.d0 X.length := Equiv.prodPUnit _
  set e2 : Sys I ≃ Sys I × Unit := (Equiv.prodPUnit _).symm
  have hA' : A.submatrix e1 e1 ∈ Matrix.unitaryGroup _ ℂ := unitary_submatrix A hA e1
  have hL := liftSysX_unitary hXs hXn hsn _ hA'
  have e : liftSys I X A = (liftSysX I X (A.submatrix e1 e1)).submatrix e2 e2 := by
    ext σ' σ
    simp only [liftSys, liftSysX, Matrix.submatrix_apply, Matrix.of_apply]
    rfl
  rw [e]
  exact unitary_submatrix _ hL e2

end Lift2

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

open scoped Kronecker

section Bath
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

lemma kron_one_unitary {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℂ) (hA : A ∈ Matrix.unitaryGroup m ℂ) :
    (A ⊗ₖ (1 : Matrix k k ℂ)) ∈ Matrix.unitaryGroup (m × k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hA, Matrix.mul_one,
    Matrix.one_kronecker_one]

lemma sysOnly_eq (U : Matrix σ σ ℂ) : sysOnly (β := β) (d := d) U = U ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext p q
  simp only [sysOnly, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma sysOnly_unitary (U : Matrix σ σ ℂ) (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    sysOnly (β := β) (d := d) U ∈ Matrix.unitaryGroup _ ℂ := by
  rw [sysOnly_eq]; exact kron_one_unitary U hU

lemma sysOnly_conjTranspose (U : Matrix σ σ ℂ) :
    (sysOnly (β := β) (d := d) U)ᴴ = sysOnly Uᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, sysOnly, Matrix.of_apply]
  by_cases h : p.2 = q.2
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma sysOnly_one : sysOnly (σ := σ) (β := β) (d := d) 1 = 1 := by
  rw [sysOnly_eq, Matrix.one_kronecker_one]

/-- Split the bath configuration at bath `b`. -/
def eB (b : β) : OccSp σ β d ≃ (σ × Fin (d + 1)) × ({c // c ≠ b} → Fin (d + 1)) :=
  ((Equiv.refl σ).prodCongr (Equiv.funSplitAt b (Fin (d + 1)))).trans (Equiv.prodAssoc _ _ _).symm

lemma eB_apply (b : β) (p : OccSp σ β d) :
    eB b p = ((p.1, p.2 b), fun c => p.2 c.1) := rfl

lemma onBath_eq (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    onBath (σ := σ) (β := β) (d := d) b A = (A ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (eB b) (eB b) := by
  classical
  ext p q
  simp only [onBath, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, eB_apply]
  have hiff : (∀ c, c ≠ b → p.2 c = q.2 c) ↔ (fun c : {c // c ≠ b} => p.2 c.1) = fun c => q.2 c.1 := by
    constructor
    · intro h; funext c; exact h c.1 c.2
    · intro h c hc; exact congrFun h ⟨c, hc⟩
  by_cases h : ∀ c, c ≠ b → p.2 c = q.2 c
  · rw [if_pos h, if_pos (hiff.mp h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

lemma onBath_unitary (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) :
    onBath (σ := σ) (β := β) (d := d) b A ∈ Matrix.unitaryGroup _ ℂ := by
  rw [onBath_eq]
  exact unitary_submatrix _ (kron_one_unitary A hA) (eB b)

lemma onBath_conjTranspose (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    (onBath (σ := σ) (β := β) (d := d) b A)ᴴ = onBath b Aᴴ := by
  rw [onBath_eq, onBath_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- A gate that preserves the occupation of bath `b` does not touch it. -/
lemma not_touches_of (M : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (b : β)
    (hM : ∀ p q, M p q ≠ 0 → p.2 b = q.2 b) : ¬ Touches M b := by
  classical
  simp only [Touches, not_not]
  ext p q
  simp only [projOcc, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_singleton, forall_eq]
  by_cases h : M p q = 0
  · simp [h]
  · rw [hM p q h, mul_comm]

lemma not_touches_sysOnly (U : Matrix σ σ ℂ) (b : β) :
    ¬ Touches (sysOnly (β := β) (d := d) U) b := by
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [sysOnly, Matrix.of_apply] at hpq
  by_cases h : p.2 = q.2
  · rw [h]
  · simp [h] at hpq

lemma not_touches_onBath (b b' : β) (hb : b' ≠ b)
    (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    ¬ Touches (onBath (σ := σ) (β := β) (d := d) b' A) b := by
  classical
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [onBath, Matrix.of_apply] at hpq
  by_cases h : ∀ c, c ≠ b' → p.2 c = q.2 c
  · exact h b (Ne.symm hb)
  · simp [h] at hpq

/-- Every collision gate touches at most one bath. -/
lemma touches_one (g : CollGate σ β d) (b c : β) (hb : Touches g.mat b) (hc : Touches g.mat c) :
    b = c := by
  cases g with
  | ham U => exact absurd hb (not_touches_sysOnly U b)
  | jump b' J h lam adj =>
    by_cases h1 : b' = b
    · by_cases h2 : b' = c
      · rw [← h1, ← h2]
      · exact absurd hc (not_touches_onBath c b' h2 _)
    · exact absurd hb (not_touches_onBath b b' h1 _)

end Bath

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

section Gates
variable {P : Params} (I : Instance P) (M : ℕ) (h : ℝ)

open Classical in
/-- The collision gate of a word letter. -/
noncomputable def toCG (x : Fin I.nT × Fin M × Bool) : CollGate (Sys I) (BJ I M) (dEm1 P) :=
  if hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained then
    .jump ⟨(x.1, x.2.1), hJ⟩ (liftJ (I := I) (X := (I.term x.1).supp) (Jloc (I.term x.1))) h
      (lamE I x.1) x.2.2
  else if (I.term x.1).Retained then
    .ham (if x.2.2 then (liftSys I (I.term x.1).supp (cayley ((h : ℂ) • (I.term x.1).hamC)))ᴴ
      else liftSys I (I.term x.1).supp (cayley ((h : ℂ) • (I.term x.1).hamC)))
  else .ham 1

variable {I M h}

lemma toCG_mat (hI : I.Valid) (x : Fin I.nT × Fin M × Bool) :
    (toCG I M h x).mat = if x.2.2 then (occGate I M h x.1 x.2.1)ᴴ else occGate I M h x.1 x.2.1 := by
  classical
  have hXs := hI.supp_sub x.1
  have hXn := hI.supp_nodup x.1
  have hsn := hI.sites_nodup
  unfold toCG occGate
  by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
  · rw [dif_pos hJ, dif_pos hJ]
    simp only [CollGate.mat]
    rw [cayleyJ_liftJ hXs hXn hsn]
    by_cases ha : x.2.2 = true
    · rw [if_pos ha, if_pos ha]
      exact (onBath_conjTranspose _ _).symm
    · rw [if_neg ha, if_neg ha]
  · rw [dif_neg hJ, dif_neg hJ]
    by_cases hR : (I.term x.1).Retained
    · rw [if_pos hR, if_pos hR]
      simp only [CollGate.mat]
      by_cases ha : x.2.2 = true
      · rw [if_pos ha, if_pos ha, sysOnly_conjTranspose]
      · rw [if_neg ha, if_neg ha]
    · rw [if_neg hR, if_neg hR]
      simp only [CollGate.mat, sysOnly_one]
      split_ifs <;> simp

lemma toCG_unitary (hI : I.Valid) (x : Fin I.nT × Fin M × Bool) :
    (toCG I M h x).mat ∈ Matrix.unitaryGroup _ ℂ := by
  classical
  have hXs := hI.supp_sub x.1
  have hXn := hI.supp_nodup x.1
  have hsn := hI.sites_nodup
  unfold toCG
  by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
  · rw [dif_pos hJ]
    simp only [CollGate.mat]
    have hU : cayleyJ h (liftJ (I := I) (X := (I.term x.1).supp) (Jloc (I.term x.1))) ∈
        Matrix.unitaryGroup _ ℂ := by
      unfold cayleyJ
      apply TN3.cayley_unitary
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian' _).eq]
      simp [Complex.conj_ofReal]
    apply onBath_unitary
    split_ifs
    · exact Unitary.star_mem hU
    · exact hU
  · rw [dif_neg hJ]
    by_cases hR : (I.term x.1).Retained
    · rw [if_pos hR]
      simp only [CollGate.mat]
      have hham : ((h : ℂ) • (I.term x.1).hamC).IsHermitian := by
        have hnj : ¬ (I.term x.1).IsJump := fun hj => hJ ⟨hj, hR⟩
        unfold Term.hamC
        revert hnj
        cases hd : (I.term x.1).data with
        | ham H =>
          intro _
          have := hI.herm x.1 H hd
          simp only
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, this.eq]
          simp [Complex.conj_ofReal]
        | jump L =>
          intro hnj
          exact absurd (by unfold Term.IsJump; rw [hd]; trivial) hnj
      have hU := liftSys_unitary hXs hXn hsn _ (TN3.cayley_unitary _ hham)
      apply sysOnly_unitary
      split_ifs
      · exact Unitary.star_mem hU
      · exact hU
    · rw [if_neg hR]
      simp only [CollGate.mat, sysOnly_one]
      exact one_mem _

lemma wordU_eq (hI : I.Valid) (w : Word I M) :
    wordU I M h w = orderedProd ((w.map (toCG I M h)).map CollGate.mat) := by
  unfold wordU
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (toCG_mat hI x).symm

end Gates

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

lemma opNorm_eq' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm A = ‖A‖ := rfl

lemma opNorm_sq_le_frob {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  set F := ∑ i, ∑ j, ‖A i j‖ ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb : ‖A‖ ≤ Real.sqrt F := by
    refine TN3.opNorm_le_of_vn _ _ (Real.sqrt_nonneg _) fun v => ?_
    have key : TN3.vn (A *ᵥ v) ^ 2 ≤ (Real.sqrt F * TN3.vn v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF0, TN3.vn_sq, TN3.vn_sq, hF, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
      calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := h2
    exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (TN3.vn_nonneg _)) two_ne_zero).mp key
  calc ‖A‖ ^ 2 ≤ Real.sqrt F ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = F := Real.sq_sqrt hF0

lemma sum_fin_dite_le {n m : ℕ} (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) ≤ ∑ i : Fin m, g i := by
  set F : ℕ → ℝ := fun k => if h : k < m then g ⟨k, h⟩ else 0 with hFdef
  have h1 : ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) = ∑ k ∈ Finset.range n, F k :=
    Fin.sum_univ_eq_sum_range F n
  have h2 : ∑ i : Fin m, g i = ∑ k ∈ Finset.range m, F k := by
    rw [← Fin.sum_univ_eq_sum_range F m]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hFdef, i.isLt]
  rw [h1, h2]
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    simp only [hFdef]; split_ifs; exact hg _; exact le_refl _
  have hFz : ∀ k, m ≤ k → F k = 0 := fun k hk => by
    simp only [hFdef]; rw [dif_neg (by omega)]
  by_cases hnm : n ≤ m
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
      (fun k _ _ => hF0 k)
  · push_neg at hnm
    rw [← Finset.sum_range_add_sum_Ico _ hnm.le]
    have : ∑ k ∈ Finset.Ico m n, F k = 0 :=
      Finset.sum_eq_zero fun k hk => hFz k (Finset.mem_Ico.mp hk).1
    rw [this, add_zero]

lemma norm_cmat_sq {d0 m : ℕ} (A : QIMat d0 m) (s s' : LocBasis d0 m) :
    ‖cmat A s s'‖ ^ 2 = (((A s s').1 : ℝ) ^ 2 + ((A s s').2 : ℝ) ^ 2) := by
  simp only [cmat, Matrix.map_apply, toC]
  rw [← Complex.normSq_eq_norm_sq]
  have : ((A s s').1 : ℂ) + ((A s s').2 : ℂ) * Complex.I =
      (((A s s').1 : ℝ) : ℂ) + (((A s s').2 : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [this, Complex.normSq_add_mul_I]

lemma frob_cmat {d0 m : ℕ} (A : QIMat d0 m) :
    ∑ s, ∑ s', ‖cmat A s s'‖ ^ 2 = ((frobSqQ A : ℚ) : ℝ) := by
  simp only [norm_cmat_sq, frobSqQ]
  push_cast
  rfl

variable {P : Params}

lemma frob_Jloc (t : Term P) (L : List (QIMat P.d0 t.supp.length)) (hd : t.data = .jump L) :
    ∑ p, ∑ s, ‖Jloc t p s‖ ^ 2 ≤ ((t.frobSq : ℚ) : ℝ) := by
  have hj : t.jumpsC = L.map cmat := by unfold Term.jumpsC; rw [hd]
  have hf : t.frobSq = (L.map frobSqQ).sum := by unfold Term.frobSq; rw [hd]
  have e1 : ∀ p : Fin (dEm1 P) × LocBasis P.d0 t.supp.length, ∀ s,
      ‖Jloc t p s‖ ^ 2 = if h : p.1.val < L.length then ‖cmat (L.get ⟨p.1.val, h⟩) p.2 s‖ ^ 2
        else 0 := by
    intro p s
    simp only [Jloc, Matrix.of_apply]
    have hlen : t.jumpsC.length = L.length := by rw [hj, List.length_map]
    by_cases h : p.1.val < L.length
    · rw [dif_pos (hlen ▸ h), dif_pos h]
      simp only [List.get_eq_getElem]
      rw [List.getElem_of_eq hj, List.getElem_map]
    · rw [dif_neg (by rw [hlen]; exact h), dif_neg h, norm_zero]
      norm_num
  simp only [e1]
  rw [Fintype.sum_prod_type]
  have e2 : ∀ μ : Fin (dEm1 P), ∑ s : LocBasis P.d0 t.supp.length, ∑ s',
      (if h : μ.val < L.length then ‖cmat (L.get ⟨μ.val, h⟩) s s'‖ ^ 2 else 0) =
      if h : μ.val < L.length then ∑ s, ∑ s', ‖cmat (L.get ⟨μ.val, h⟩) s s'‖ ^ 2 else 0 := by
    intro μ
    split_ifs <;> simp
  simp only [e2]
  refine (sum_fin_dite_le (fun i : Fin L.length => ∑ s, ∑ s', ‖cmat (L.get i) s s'‖ ^ 2)
    (fun i => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => sq_nonneg _)).trans
    (le_of_eq ?_)
  simp only [frob_cmat]
  rw [hf, Rat.cast_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  simp [List.get_eq_getElem]

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

lemma dyadic_sq_ge (F : ℝ) : 4 * F ≤ dyadicScale F ^ 2 := by
  unfold dyadicScale
  set k : ℤ := ⌈Real.logb 4 (4 * F)⌉ with hk
  by_cases hF : F ≤ 0
  · nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  · push_neg at hF
    have h4F : 0 < 4 * F := by linarith
    have e1 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_intCast, sq, ← mul_zpow]; norm_num
    rw [e1]
    have h2 : Real.logb 4 (4 * F) ≤ (k : ℝ) := Int.le_ceil _
    calc 4 * F = (4 : ℝ) ^ (Real.logb 4 (4 * F)) := (Real.rpow_logb (by norm_num) (by norm_num) h4F).symm
      _ ≤ (4 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

variable {P : Params}

lemma jump_gate_cond {I : Instance P} (hI : I.Valid) (e : Fin I.nT)
    (hJ : (I.term e).IsJump ∧ (I.term e).Retained) :
    4 * opNorm (liftJ (I := I) (X := (I.term e).supp) (Jloc (I.term e))) ^ 2 ≤ lamE I e := by
  have hXs := hI.supp_sub e
  have hXn := hI.supp_nodup e
  have hsn := hI.sites_nodup
  rw [opNorm_eq']
  have h1 := norm_liftJ_le (I := I) hXs hXn hsn (Jloc (I.term e))
  have h2 := opNorm_sq_le_frob (Jloc (I.term e))
  obtain ⟨hj, hR⟩ := hJ
  unfold Term.IsJump at hj
  unfold lamE
  rw [if_pos hR]
  revert hj
  cases hd : (I.term e).data with
  | ham H => intro hj; exact absurd hj (by simp)
  | jump L =>
    intro _
    have h3 := frob_Jloc (I.term e) L hd
    have h4 := dyadic_sq_ge (((I.term e).frobSq : ℚ) : ℝ)
    have h5 : ‖liftJ (I := I) (X := (I.term e).supp) (Jloc (I.term e))‖ ^ 2 ≤
        ‖Jloc (I.term e)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only
    linarith

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

section Assembly
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

lemma orderedProd_append' {n : Type*} [Fintype n] [DecidableEq n] (l1 l2 : List (Matrix n n ℂ)) :
    orderedProd (l1 ++ l2) = orderedProd l2 * orderedProd l1 := by
  unfold orderedProd
  rw [List.foldl_append]
  generalize List.foldl (fun acc A => A * acc) 1 l1 = X
  induction l2 generalizing X with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (a * X), ih (a * 1), Matrix.mul_one, Matrix.mul_assoc]

lemma aBound_append (l1 l2 : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ)) (b : β) :
    aBound (l1 ++ l2) b = aBound l1 b + aBound l2 b := by
  simp [aBound, List.map_append, List.sum_append]

lemma aBound_nonneg (Us : List (Matrix (OccSp σ β d) (OccSp σ β d) ℂ)) (b : β) :
    0 ≤ aBound Us b := by
  classical
  unfold aBound
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨U, _, rfl⟩ := hx
  split_ifs
  · exact norm_nonneg _
  · exact le_refl _

lemma loewner_mono {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c c' : ℝ)
    (h : LoewnerLE A ((c : ℂ) • (1 : Matrix n n ℂ))) (hc : c ≤ c') :
    LoewnerLE A ((c' : ℂ) • (1 : Matrix n n ℂ)) := by
  unfold LoewnerLE at h ⊢
  have e : (c' : ℂ) • (1 : Matrix n n ℂ) - A = ((c : ℂ) • (1 : Matrix n n ℂ) - A) +
      (((c' - c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    push_cast
    rw [sub_smul]; abel
  rw [e]
  refine h.add ?_
  have : (((c' - c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = Matrix.diagonal fun _ => ((c' - c : ℝ) : ℂ) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [this]
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr (by linarith)

lemma occBounds_mono (Bc : Finset β) (a a' : β → ℝ) (Y : Matrix (OccSp σ β d) σ ℂ)
    (h : OccBounds Bc a Y) (ha : ∀ b, 0 ≤ a b) (haa : ∀ b, a b ≤ a' b) : OccBounds Bc a' Y := by
  obtain ⟨h1, h2, h3⟩ := h
  have hprod : ∀ (F : Finset β) (z : ℝ), 1 ≤ z →
      ∏ b ∈ F, (1 + (z - 1) * a b ^ 2) ≤ ∏ b ∈ F, (1 + (z - 1) * a' b ^ 2) := by
    intro F z hz
    apply Finset.prod_le_prod
    · intro b _; nlinarith [sq_nonneg (a b)]
    · intro b _
      have := pow_le_pow_left₀ (ha b) (haa b) 2
      nlinarith
  refine ⟨fun F hF => (h1 F hF).trans (Finset.prod_le_prod (fun b _ => ha b) (fun b _ => haa b)),
    fun z hz => loewner_mono _ _ _ (h2 z hz) (hprod Bc z hz), fun b hb z hz => ?_⟩
  refine loewner_mono _ _ _ (h3 b hb z hz) ?_
  apply mul_le_mul (pow_le_pow_left₀ (ha b) (haa b) 2) (hprod _ z hz)
  · apply Finset.prod_nonneg; intro c _; nlinarith [sq_nonneg (a c)]
  · exact sq_nonneg _

end Assembly

section Assembly2
variable {P : Params} {I : Instance P} {M : ℕ} {h : ℝ}

lemma wordU_append (w1 w2 : Word I M) :
    wordU I M h (w1 ++ w2) = wordU I M h w2 * wordU I M h w1 := by
  unfold wordU
  rw [List.map_append, orderedProd_append']

/-- Occupation bounds for every prefix of a full word, with the bounds of the full word. -/
lemma occ_prefix (hI : I.Valid) (Bc : Finset (BJ I M)) (W1 W2 : Word I M) :
    OccBounds Bc (aBound (((W1 ++ W2).map (toCG I M h)).map CollGate.mat))
      (wordU I M h W1 * E0 I M) := by
  have hL := (LindbladShallow.lemma_3_6 (σ := Sys I) (β := BJ I M) (d := dEm1 P) Bc).1
    ((W1.map (toCG I M h)).map CollGate.mat)
    (by
      intro U hU
      simp only [List.mem_map] at hU
      obtain ⟨g, hg, rfl⟩ := hU
      obtain ⟨x, _, rfl⟩ := hg
      exact toCG_unitary hI x)
    (by
      intro U hU b c hb hc
      simp only [List.mem_map] at hU
      obtain ⟨g, _, rfl⟩ := hU
      exact touches_one g b c hb hc)
  rw [wordU_eq hI]
  refine occBounds_mono Bc _ _ _ hL (fun b => aBound_nonneg _ b) fun b => ?_
  rw [List.map_append, List.map_append, aBound_append]
  linarith [aBound_nonneg ((W2.map (toCG I M h)).map CollGate.mat) b]

end Assembly2

end T37

namespace T37

open scoped Matrix.Norms.L2Operator

lemma list_sum_filter_eq {X : Type*} (l : List X) (p : X → Bool) (F : X → ℝ)
    (h : ∀ x ∈ l, p x = false → F x = 0) : (l.map F).sum = ((l.filter p).map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · have hp' : p a = false := by simpa using hp
      simp [List.filter_cons, hp', ih', h a List.mem_cons_self hp']

section SumBound
variable {P : Params} {I : Instance P} {M : ℕ} {h : ℝ}

/-- Membership of a jump collision gate's bath in `Bc`. -/
noncomputable def inBc (Bc : Finset (BJ I M)) : CollGate (Sys I) (BJ I M) (dEm1 P) → Bool
  | .jump b _ _ _ _ => decide (b ∈ Bc)
  | .ham _ => false

/-- A jump collision gate on bath `b`. -/
noncomputable def isJb (b : BJ I M) : CollGate (Sys I) (BJ I M) (dEm1 P) → Bool
  | .jump b' _ _ _ _ => decide (b' = b)
  | .ham _ => false

/-- The weight `h λ` of a collision gate. -/
noncomputable def wtG : CollGate (Sys I) (BJ I M) (dEm1 P) → ℝ
  | .jump _ _ h lam _ => h * lam
  | .ham _ => 0

lemma toCG_jump_or_ham (x : Fin I.nT × Fin M × Bool) :
    (∃ hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained,
      toCG I M h x = .jump ⟨(x.1, x.2.1), hJ⟩ (liftJ (I := I) (X := (I.term x.1).supp)
        (Jloc (I.term x.1))) h (lamE I x.1) x.2.2) ∨
    ((¬ ((I.term x.1).IsJump ∧ (I.term x.1).Retained)) ∧ ∃ U, toCG I M h x = .ham U) := by
  classical
  unfold toCG
  by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
  · left; exact ⟨hJ, by rw [dif_pos hJ]⟩
  · right
    refine ⟨hJ, ?_⟩
    rw [dif_neg hJ]
    split_ifs
    all_goals exact ⟨_, rfl⟩

lemma sum_bound (hI : I.Valid) (hh : 0 ≤ h) (Bc : Finset (BJ I M)) (W : Word I M) (ν : ℕ)
    (Sig : ℝ)
    (hvis : ∀ b : Fin I.nT × Fin M, (W.filter (fun x => decide ((x.1, x.2.1) = b))).length ≤ ν)
    (hwt : ((W.filter (fun x => decide ((x.1, x.2.1) ∈ Bc.map (Function.Embedding.subtype _)))).map
        (fun x => h * lamE I x.1)).sum ≤ Sig) :
    ∑ b ∈ Bc, aBound ((W.map (toCG I M h)).map CollGate.mat) b ^ 2 ≤ ν * Sig / 4 := by
  set gs := (W.map (toCG I M h)).filter (inBc Bc) with hgs
  have hsame : ∀ b ∈ Bc, aBound ((W.map (toCG I M h)).map CollGate.mat) b =
      aBound (gs.map CollGate.mat) b := by
    intro b hb
    rw [hgs]
    generalize W.map (toCG I M h) = L
    unfold aBound
    rw [List.map_map, List.map_map]
    apply list_sum_filter_eq
    intro g _ hg
    simp only [Function.comp]
    rw [if_neg]
    cases g with
    | ham U => exact not_touches_sysOnly U b
    | jump b' J h' lam adj =>
      have : b' ≠ b := by
        intro hbb; simp only [inBc] at hg; rw [hbb] at hg; simp [hb] at hg
      exact not_touches_onBath b b' this _
  rw [Finset.sum_congr rfl fun b hb => by rw [hsame b hb]]
  refine (LindbladShallow.lemma_3_6 (σ := Sys I) (β := BJ I M) (d := dEm1 P) Bc).2 gs ν Sig
    ?_ ?_ ?_
  · intro g hg b J h' lam adj hgeq
    rw [hgs, List.mem_filter, List.mem_map] at hg
    obtain ⟨⟨x, _, rfl⟩, _⟩ := hg
    rcases toCG_jump_or_ham (h := h) x with ⟨hJ, hx⟩ | ⟨_, U, hx⟩
    · rw [hx] at hgeq
      injection hgeq with h1 h2 h3 h4 h5
      subst h2 h3 h4
      exact ⟨hh, jump_gate_cond hI x.1 hJ⟩
    · rw [hx] at hgeq; cases hgeq
  · intro b
    refine le_trans ?_ (hvis b.1)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, hgs, List.countP_filter,
      List.countP_map]
    apply List.countP_mono_left
    intro x _ hx
    rcases toCG_jump_or_ham (h := h) x with ⟨hJ, hxe⟩ | ⟨_, U, hxe⟩
    · simp only [Function.comp, hxe, Bool.and_eq_true, decide_eq_true_eq] at hx
      simp only [decide_eq_true_eq]
      obtain ⟨h1, _⟩ := hx
      rw [← h1]
    · simp [Function.comp, hxe] at hx
  · refine le_trans (le_of_eq ?_) hwt
    rw [hgs]
    clear hvis hwt hsame hgs
    clear_value gs
    clear gs
    induction W with
    | nil => simp
    | cons x W ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      rcases toCG_jump_or_ham (h := h) x with ⟨hJ, hxe⟩ | ⟨hnJ, U, hxe⟩
      · rw [hxe]
        by_cases hm : (⟨(x.1, x.2.1), hJ⟩ : BJ I M) ∈ Bc
        · have h1 : inBc Bc (.jump ⟨(x.1, x.2.1), hJ⟩ (liftJ (I := I) (X := (I.term x.1).supp)
              (Jloc (I.term x.1))) h (lamE I x.1) x.2.2) = true := by
            simp only [inBc, decide_eq_true_eq]; exact hm
          have h2 : decide ((x.1, x.2.1) ∈ Bc.map (Function.Embedding.subtype _)) = true :=
            decide_eq_true (Finset.mem_map.mpr ⟨_, hm, rfl⟩)
          rw [if_pos h1, if_pos h2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
        · have h1 : inBc Bc (.jump ⟨(x.1, x.2.1), hJ⟩ (liftJ (I := I) (X := (I.term x.1).supp)
              (Jloc (I.term x.1))) h (lamE I x.1) x.2.2) = false := by
            simp only [inBc, decide_eq_false_iff_not]; exact hm
          have h2 : decide ((x.1, x.2.1) ∈ Bc.map (Function.Embedding.subtype _)) = false := by
            apply decide_eq_false
            intro hmem
            obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp hmem
            apply hm
            have : b = ⟨(x.1, x.2.1), hJ⟩ := Subtype.ext hbe
            rw [← this]; exact hb
          rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide), ih]
      · rw [hxe]
        have h1 : inBc Bc (CollGate.ham (σ := Sys I) (β := BJ I M) (d := dEm1 P) U) = false := rfl
        have h2 : decide ((x.1, x.2.1) ∈ Bc.map (Function.Embedding.subtype _)) = false := by
          apply decide_eq_false
          intro hmem
          obtain ⟨b, _, hbe⟩ := Finset.mem_map.mp hmem
          apply hnJ
          have := b.2
          rw [Function.Embedding.coe_subtype] at hbe
          rw [hbe] at this
          exact this
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide), ih]

end SumBound

end T37

namespace T37

section Count
variable {P : Params} {I : Instance P} {M : ℕ}

/-- The number of visits of the label `b` in a word. -/
def cnt (b : Fin I.nT × Fin M) (w : Word I M) : ℕ :=
  w.countP (fun x => decide ((x.1, x.2.1) = b))

lemma cnt_append (b : Fin I.nT × Fin M) (w1 w2 : Word I M) :
    cnt b (w1 ++ w2) = cnt b w1 + cnt b w2 := List.countP_append

lemma cnt_adjWord (b : Fin I.nT × Fin M) (w : Word I M) : cnt b (adjWord w) = cnt b w := by
  unfold cnt adjWord
  rw [List.countP_reverse, List.countP_map]
  rfl

lemma cnt_flatMap {α : Type*} (b : Fin I.nT × Fin M) (l : List α) (f : α → Word I M) :
    cnt b (l.flatMap f) = (l.map fun a => cnt b (f a)).sum := by
  unfold cnt
  rw [List.countP_flatMap]
  rfl

lemma length_le_one_of_eq {α : Type*} (l : List α) (c : α) (hn : l.Nodup) (h : ∀ x ∈ l, x = c) :
    l.length ≤ 1 := by
  have hs : l ⊆ [c] := fun x hx => by rw [h x hx]; exact List.mem_singleton_self c
  have := (hn.subperm hs).length_le
  simpa using this

lemma cnt_le_one (b : Fin I.nT × Fin M) (w : Word I M) (hn : w.Nodup)
    (hf : ∀ x ∈ w, x.2.2 = false) : cnt b w ≤ 1 := by
  unfold cnt
  rw [List.countP_eq_length_filter]
  apply length_le_one_of_eq _ (b.1, b.2, false) (hn.filter _)
  intro x hx
  rw [List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨hxw, hxb⟩ := hx
  have h2 := hf x hxw
  obtain ⟨e, m, a⟩ := x
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq] at hxb h2 ⊢
  exact ⟨hxb.1, hxb.2, h2⟩

lemma mem_fwdWord (act : Fin I.nT → Prop) (Ω : Set (Site P)) (periods : List (Fin M))
    (x : Fin I.nT × Fin M × Bool) (hx : x ∈ fwdWord I M act Ω periods) :
    x.2.1 ∈ periods ∧ x.2.2 = false ∧ (I.term x.1).Retained ∧ ∀ y ∈ (I.term x.1).supp, y ∈ Ω := by
  classical
  unfold fwdWord at hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hx
  obtain ⟨m, hm, e, ⟨_, hR, hΩ⟩, rfl⟩ := hx
  exact ⟨hm, rfl, hR, hΩ⟩

lemma fwdWord_nodup (act : Fin I.nT → Prop) (Ω : Set (Site P)) (periods : List (Fin M))
    (hp : periods.Nodup) : (fwdWord I M act Ω periods).Nodup := by
  classical
  unfold fwdWord
  rw [List.nodup_flatMap]
  refine ⟨fun m _ => ?_, ?_⟩
  · apply List.Nodup.map
    · intro e e' hee; simp only [Prod.mk.injEq] at hee; exact hee.1
    · exact (List.nodup_finRange _).filter _
  · refine hp.imp fun {m m'} hmm => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨e, _, rfl⟩ := hx
    obtain ⟨e', _, he'⟩ := hx'
    simp only [Prod.mk.injEq] at he'
    exact hmm he'.2.1.symm

open Classical in
lemma cnt_fwdWord_le (b : Fin I.nT × Fin M) (act : Fin I.nT → Prop) (Ω : Set (Site P))
    (periods : List (Fin M)) (hp : periods.Nodup) :
    cnt b (fwdWord I M act Ω periods) ≤
      (if b.2 ∈ periods ∧ (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ Ω then 1 else 0) := by
  classical
  split_ifs with hc
  · refine cnt_le_one b _ (fwdWord_nodup act Ω periods hp) fun x hx => ?_
    exact (mem_fwdWord act Ω periods x hx).2.1
  · apply le_of_eq
    unfold cnt
    rw [List.countP_eq_zero]
    intro x hx hxb
    rw [decide_eq_true_eq] at hxb
    apply hc
    obtain ⟨h1, _, h3, h4⟩ := mem_fwdWord act Ω periods x hx
    rw [← hxb]
    exact ⟨h1, h3, h4⟩

lemma cnt_fwdWord_le_one (b : Fin I.nT × Fin M) (act : Fin I.nT → Prop) (Ω : Set (Site P))
    (periods : List (Fin M)) (hp : periods.Nodup) : cnt b (fwdWord I M act Ω periods) ≤ 1 := by
  refine (cnt_fwdWord_le b act Ω periods hp).trans ?_
  split_ifs <;> omega

end Count

section Windows

lemma windowPeriods_nodup (M r j : ℕ) : (windowPeriods M r j).Nodup :=
  (List.nodup_finRange M).filter _

lemma mem_windowPeriods {M r j : ℕ} {m : Fin M} :
    m ∈ windowPeriods M r j ↔ j * (M / r) ≤ m.val ∧ m.val < (j + 1) * (M / r) := by
  unfold windowPeriods
  simp

lemma window_unique {M r j j' : ℕ} {m : Fin M} (h : m ∈ windowPeriods M r j)
    (h' : m ∈ windowPeriods M r j') : j = j' := by
  rw [mem_windowPeriods] at h h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (j + 1) * (M / r) ≤ j' * (M / r) := Nat.mul_le_mul_right _ hlt
    omega
  · have : (j' + 1) * (M / r) ≤ j * (M / r) := Nat.mul_le_mul_right _ hlt
    omega

lemma sum_windows_le {M r : ℕ} (m : Fin M) (l : List ℕ) (hl : l.Nodup) :
    (l.map fun j => if m ∈ windowPeriods M r j then 1 else 0).sum ≤ 1 := by
  classical
  have e : (l.map fun j => if m ∈ windowPeriods M r j then 1 else 0).sum =
      (l.filter fun j => decide (m ∈ windowPeriods M r j)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih hl.of_cons, List.filter_cons]
      split_ifs with h1 h2 h2
      · simp [Nat.add_comm]
      · simp at h2; exact absurd h1 h2
      · simp at h2; exact absurd h2 h1
      · simp
  rw [e]
  by_cases h0 : (l.filter fun j => decide (m ∈ windowPeriods M r j)) = []
  · rw [h0]; simp
  · obtain ⟨j0, hj0⟩ := List.exists_mem_of_ne_nil _ h0
    apply length_le_one_of_eq _ j0 (hl.filter _)
    intro j hj
    rw [List.mem_filter, decide_eq_true_eq] at hj hj0
    exact window_unique hj.2 hj0.2

end Windows

end T37

namespace T37

section CallCount
variable {P : Params} {I : Instance P} {M : ℕ}

lemma sum_ite_nodup_le (L : List ℕ) (hL : L.Nodup) (a : ℕ) (v : ℕ) :
    (L.map fun c => if a = c then v else 0).sum ≤ v := by
  classical
  have e : (L.map fun c => if a = c then v else 0).sum = v * (L.filter fun c => decide (a = c)).length := by
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons, List.sum_cons, ih hL.of_cons, List.filter_cons]
      by_cases hx : a = x
      · simp [hx]; ring
      · simp [hx]
  rw [e]
  have h1 : (L.filter fun c => decide (a = c)).length ≤ 1 := by
    apply length_le_one_of_eq _ a (hL.filter _)
    intro c hc
    rw [List.mem_filter, decide_eq_true_eq] at hc
    exact hc.2.symm
  calc v * (L.filter fun c => decide (a = c)).length ≤ v * 1 := Nat.mul_le_mul_left _ h1
    _ = v := Nat.mul_one v

lemma sum_colour_classes (L : List ℕ) (hL : L.Nodup) (ord : List (Fin P.D → ℤ))
    (g : (Fin P.D → ℤ) → ℕ) :
    (L.map fun c => ((ord.filter fun C => decide (colour C = c)).map g).sum).sum ≤ (ord.map g).sum := by
  induction ord with
  | nil => simp
  | cons C ord ih =>
    have e : ∀ c : ℕ, ((List.filter (fun C' => decide (colour C' = c)) (C :: ord)).map g).sum =
        (if colour C = c then g C else 0) +
          ((ord.filter fun C' => decide (colour C' = c)).map g).sum := by
      intro c
      rw [List.filter_cons]
      by_cases hc : colour C = c
      · simp [hc]
      · simp [hc]
    simp only [e]
    rw [List.sum_map_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (sum_ite_nodup_le L hL (colour C) (g C)) ih

open Classical in
lemma cnt_windows (b : Fin I.nT × Fin M) (R r c' : ℕ) (C : Fin P.D → ℤ) (l : List ℕ)
    (hl : l.Nodup) :
    (l.map fun j => cnt b (winWord I M R r c' C j)).sum ≤
      (if (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ OmegaC I R C then 1 else 0) := by
  have h1 : ∀ j ∈ l, cnt b (winWord I M R r c' C j) ≤
      (if (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ OmegaC I R C then 1 else 0) *
        (if b.2 ∈ windowPeriods M r j then 1 else 0) := by
    intro j _
    unfold winWord
    refine (cnt_fwdWord_le b _ _ _ (windowPeriods_nodup M r j)).trans ?_
    split_ifs <;> simp_all
  refine (List.sum_le_sum h1).trans ?_
  rw [List.sum_map_mul_left]
  have h2 := sum_windows_le (r := r) b.2 l hl
  split_ifs
  · simpa using h2
  · simp

open Classical in
lemma cnt_factorCalls (b : Fin I.nT × Fin M) (R r : ℕ) (C : Fin P.D → ℤ) :
    cnt b ((factorCalls I M R r C).flatMap callImpl) ≤
      2 * (if (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ OmegaC I R C then 1 else 0) := by
  unfold factorCalls
  rw [List.flatMap_append, cnt_append, List.flatMap_map, List.flatMap_map, cnt_flatMap, cnt_flatMap]
  have e1 : ∀ j, cnt b (callImpl (C, winWord I M R r (colour C - 1) C j, true)) =
      cnt b (winWord I M R r (colour C - 1) C j) := by
    intro j; simp only [callImpl, if_true]; exact cnt_adjWord b _
  have e2 : ∀ j, cnt b (callImpl (C, winWord I M R r (colour C) C j, false)) =
      cnt b (winWord I M R r (colour C) C j) := by
    intro j; simp [callImpl]
  simp only [e1, e2]
  have a1 := cnt_windows b R r (colour C - 1) C (List.range r).reverse
    (List.nodup_reverse.mpr (List.nodup_range))
  have a2 := cnt_windows b R r (colour C) C (List.range r) List.nodup_range
  omega

open Classical in
lemma cnt_callList (b : Fin I.nT × Fin M) (R r : ℕ) (ord : List (Fin P.D → ℤ)) :
    cnt b ((callList I M R r ord).flatMap callImpl) ≤
      2 * (ord.map fun C =>
        if (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ OmegaC I R C then 1 else 0).sum := by
  unfold callList
  rw [List.flatMap_assoc, cnt_flatMap]
  have h1 : ∀ c ∈ List.range' 1 (chi P),
      cnt b (((ord.filter fun C => decide (colour C = c)).flatMap fun C => factorCalls I M R r C).flatMap
        callImpl) ≤ ((ord.filter fun C => decide (colour C = c)).map fun C =>
          2 * (if (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ OmegaC I R C then 1 else 0)).sum := by
    intro c _
    rw [List.flatMap_assoc, cnt_flatMap]
    exact List.sum_le_sum fun C _ => cnt_factorCalls b R r C
  refine (List.sum_le_sum h1).trans ?_
  refine (sum_colour_classes _ List.nodup_range' ord _).trans (le_of_eq ?_)
  rw [← List.sum_map_mul_left]

end CallCount

end T37

namespace T37

section Geo
variable {P : Params} {I : Instance P} {M : ℕ}

lemma Rlen_pos : 0 < Rlen I := by
  unfold Rlen mstarE
  have := P.hrstar
  positivity

lemma two_rstar_le_Rlen : 2 * P.rstar ≤ Rlen I := by
  unfold Rlen mstarE
  have h1 : 1 ≤ 1 + ⌈Real.logb 8 (4096 * (chi P : ℝ) ^ 2 * (I.n : ℝ) * (N0 I : ℝ) ^ 2 /
    (I.ε : ℝ) ^ 2)⌉₊ := Nat.le_add_right 1 _
  calc 2 * P.rstar = 2 * P.rstar * 1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h1

lemma anchor_mem (t : Term P) (ht : t.Retained) : anchor t ∈ t.supp := by
  unfold anchor
  obtain ⟨hne, _⟩ := ht
  cases hs : t.supp with
  | nil => exact absurd hs hne
  | cons a l => simp

/-- A cube whose envelope contains the anchor of `t` lies within ℓ∞ distance 2 of `t`'s owner. -/
lemma near_owner (t : Term P) (C : Fin P.D → ℤ) (hx : anchor t ∈ OmegaC I (Rlen I) C) (j : Fin P.D) :
    owner (Rlen I) t j - 2 ≤ C j ∧ C j ≤ owner (Rlen I) t j + 2 := by
  have hR : (0 : ℤ) < (Rlen I : ℤ) := by exact_mod_cast Rlen_pos
  have h2r : 2 * (P.rstar : ℤ) ≤ (Rlen I : ℤ) := by exact_mod_cast two_rstar_le_Rlen
  obtain ⟨_, henv⟩ := hx
  obtain ⟨hlo, hhi⟩ := henv j
  unfold owner
  set R : ℤ := (Rlen I : ℤ)
  set a : ℤ := anchor t j
  constructor
  · -- a / R ≤ C j + 2, i.e. C j ≥ owner - 2
    have : a / R < C j + 3 := by
      rw [Int.ediv_lt_iff_lt_mul hR]
      nlinarith
    omega
  · have : C j - 2 ≤ a / R := by
      rw [Int.le_ediv_iff_mul_le hR]
      nlinarith
    omega

open Classical in
lemma count_cubes (t : Term P) (ord : List (Fin P.D → ℤ)) (hord : ord.Nodup) :
    (ord.map fun C => if t.Retained ∧ ∀ y ∈ t.supp, y ∈ OmegaC I (Rlen I) C then 1 else 0).sum ≤
      5 ^ P.D := by
  by_cases ht : t.Retained
  · set box : Finset (Fin P.D → ℤ) := Fintype.piFinset fun j =>
      Finset.Icc (owner (Rlen I) t j - 2) (owner (Rlen I) t j + 2) with hbox
    have hcard : box.card = 5 ^ P.D := by
      rw [hbox, Fintype.card_piFinset]
      simp only [Int.card_Icc]
      have : ∀ j : Fin P.D, (owner (Rlen I) t j + 2 + 1 - (owner (Rlen I) t j - 2)).toNat = 5 := by
        intro j; omega
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e : (ord.map fun C => if t.Retained ∧ ∀ y ∈ t.supp, y ∈ OmegaC I (Rlen I) C then 1 else 0).sum =
        (ord.filter fun C => decide (t.Retained ∧ ∀ y ∈ t.supp, y ∈ OmegaC I (Rlen I) C)).length := by
      clear hord
      induction ord with
      | nil => simp
      | cons C l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
        split_ifs with h1 h2 h2
        · simp [Nat.add_comm]
        · exact absurd (decide_eq_true h1) h2
        · exact absurd (of_decide_eq_true h2) h1
        · simp
    rw [e, ← hcard]
    set F := ord.filter fun C => decide (t.Retained ∧ ∀ y ∈ t.supp, y ∈ OmegaC I (Rlen I) C) with hF
    have hFn : F.Nodup := hord.filter _
    rw [← List.toFinset_card_of_nodup hFn]
    apply Finset.card_le_card
    intro C hC
    rw [List.mem_toFinset, hF, List.mem_filter, decide_eq_true_eq] at hC
    obtain ⟨_, _, hsub⟩ := hC
    have hx := hsub _ (anchor_mem t ht)
    rw [hbox, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact near_owner t C hx j
  · have : ∀ C, (if t.Retained ∧ ∀ y ∈ t.supp, y ∈ OmegaC I (Rlen I) C then 1 else 0) = 0 :=
      fun C => if_neg (fun h => ht h.1)
    simp [this]

end Geo

end T37

namespace T37

section Weight
variable {P : Params} {I : Instance P} {M : ℕ}

lemma regroup (W : Word I M) (S : Finset (Fin I.nT × Fin M)) (F : Fin I.nT × Fin M → ℝ) :
    ((W.filter fun x => decide ((x.1, x.2.1) ∈ S)).map fun x => F (x.1, x.2.1)).sum =
      ∑ b ∈ S, (cnt b W : ℝ) * F b := by
  induction W with
  | nil => simp [cnt]
  | cons x W ih =>
    have hc : ∀ b, (cnt b (x :: W) : ℝ) = (if (x.1, x.2.1) = b then 1 else 0) + cnt b W := by
      intro b
      unfold cnt
      rw [List.countP_cons]
      by_cases hb : (x.1, x.2.1) = b
      · simp [hb]; ring
      · simp [hb]
    simp only [hc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, List.filter_cons, ← ih]
    by_cases hS : (x.1, x.2.1) ∈ S
    · rw [if_pos (decide_eq_true hS), if_pos hS, List.map_cons, List.sum_cons]
    · rw [if_neg (fun h => hS (of_decide_eq_true h)), if_neg hS, zero_add]

lemma lamE_nonneg (e : Fin I.nT) : 0 ≤ lamE I e := by
  unfold lamE dyadicScale
  split_ifs
  · split
    · positivity
    · positivity
  · exact le_refl _

lemma le_foldr_max (l : List ℝ) (a : ℝ) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with h | h
    · rw [h]; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma siteLoad_le_lam (j : Fin I.n) : siteLoad I j ≤ lam I := by
  unfold lam
  apply le_foldr_max
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

open Classical in
/-- The total strength of the terms anchored near `C`. -/
lemma sum_lam_near (hI : I.Valid) (C : Fin P.D → ℤ) :
    ∑ e ∈ (Finset.univ.filter fun e : Fin I.nT => (I.term e).Retained ∧
        ∀ j, |owner (Rlen I) (I.term e) j - C j| ≤ 3), lamE I e ≤
      lam I * ((7 * Rlen I : ℕ) : ℝ) ^ P.D := by
  classical
  set E := Finset.univ.filter fun e : Fin I.nT => (I.term e).Retained ∧
    ∀ j, |owner (Rlen I) (I.term e) j - C j| ≤ 3 with hE
  set R : ℤ := (Rlen I : ℤ) with hRdef
  have hR : (0 : ℤ) < R := by rw [hRdef]; exact_mod_cast Rlen_pos (I := I)
  set box : Finset (Fin P.D → ℤ) := Fintype.piFinset fun j => Finset.Ico (R * (C j - 3)) (R * (C j + 4))
    with hbox
  have hcard : box.card = (7 * Rlen I) ^ P.D := by
    rw [hbox, Fintype.card_piFinset]
    simp only [Int.card_Ico]
    have : ∀ j : Fin P.D, (R * (C j + 4) - R * (C j - 3)).toNat = 7 * Rlen I := by
      intro j
      have : R * (C j + 4) - R * (C j - 3) = 7 * R := by ring
      rw [this, hRdef]
      omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmaps : ∀ e ∈ E, anchor (I.term e) ∈ box := by
    intro e he
    rw [hE, Finset.mem_filter] at he
    obtain ⟨_, _, hnear⟩ := he
    rw [hbox, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Ico]
    have hj := hnear j
    rw [abs_le] at hj
    unfold owner at hj
    set a := anchor (I.term e) j
    have h1 : R * (a / R) ≤ a := Int.mul_ediv_self_le (ne_of_gt hR)
    have h2 : a < R * (a / R + 1) := by
      have := Int.lt_ediv_add_one_mul_self a hR
      linarith
    constructor <;> nlinarith
  have hfib := Finset.sum_fiberwise_of_maps_to (s := E) (t := box) (g := fun e => anchor (I.term e))
    hmaps (fun e => lamE I e)
  rw [← hfib]
  have hle : ∀ x ∈ box, ∑ e ∈ E.filter (fun e => anchor (I.term e) = x), lamE I e ≤ lam I := by
    intro x _
    by_cases hx : x ∈ I.sites
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hx
      refine le_trans ?_ (siteLoad_le_lam j)
      unfold siteLoad
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        obtain ⟨he1, he2⟩ := he
        rw [hE, Finset.mem_filter] at he1
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hj, ← he2]
        exact anchor_mem _ he1.2.1
      · intro e _ _; exact lamE_nonneg e
    · have : E.filter (fun e => anchor (I.term e) = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hax
        rw [hE, Finset.mem_filter] at he
        apply hx
        rw [← hax]
        exact hI.supp_sub e _ (anchor_mem _ he.2.1)
      rw [this, Finset.sum_empty]
      unfold lam
      have hn : 0 < I.n := List.length_pos_iff.mpr hI.sites_ne
      have := siteLoad_le_lam (I := I) ⟨0, hn⟩
      have h0 : 0 ≤ siteLoad I ⟨0, hn⟩ := Finset.sum_nonneg fun e _ => by
        split_ifs; exact lamE_nonneg e; exact le_refl _
      unfold lam at this
      linarith
  calc ∑ x ∈ box, ∑ e ∈ E.filter (fun e => anchor (I.term e) = x), lamE I e
      ≤ ∑ x ∈ box, lam I := Finset.sum_le_sum hle
    _ = lam I * ((7 * Rlen I : ℕ) : ℝ) ^ P.D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
        push_cast
        ring

end Weight

end T37

namespace T37

section Final
variable {P : Params}

lemma foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons]; exact ih.trans (le_max_right _ _)

lemma lam_nonneg (I : Instance P) : 0 ≤ lam I := foldr_max_nonneg _

lemma tau_nonneg (I : Instance P) (hI : I.Valid) : 0 ≤ tau I := by
  unfold tau
  have hT : (0 : ℝ) < (I.T : ℝ) := by exact_mod_cast hI.T_pos
  positivity

lemma mem_callList_winWord (I : Instance P) (M R r : ℕ) (ord : List (Fin P.D → ℤ))
    (x : (Fin P.D → ℤ) × Word I M × Bool) (hx : x ∈ callList I M R r ord) :
    ∃ c C j, x.2.1 = winWord I M R r c C j := by
  unfold callList factorCalls at hx
  simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hx
  obtain ⟨c, _, C, _, (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩)⟩ := hx
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

lemma cnt_take_le (I : Instance P) {M : ℕ} (b : Fin I.nT × Fin M)
    (l : List ((Fin P.D → ℤ) × Word I M × Bool)) (k : ℕ) :
    cnt b ((l.take k).flatMap callImpl) ≤ cnt b (l.flatMap callImpl) := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [List.flatMap_append, cnt_append]
  exact Nat.le_add_right _ _

end Final

end T37

open T37 in
theorem solution {P : Params} (I : Instance P) (hI : I.Valid) (M r : ℕ) (hM : 1 ≤ M)
    (hr : 1 ≤ r) (hrM : r ∣ M) (ord : List (Fin P.D → ℤ)) (hord : ord.Nodup)
    (hordC : ∀ C, C ∈ ord ↔ C ∈ CLam I (Rlen I)) :
    let R := Rlen I
    let h := tau I / M
    let ν : ℝ := 2 * 7 ^ P.D + 4
    let Sig : ℝ := ν * lam I * tau I * (9 * (R : ℝ)) ^ P.D
    ∀ (k : ℕ) (hk : k < (callList I M R r ord).length),
      let x := (callList I M R r ord).get ⟨k, hk⟩
      let Yin := prefixY I M R r h ord k
      ∃ a : BJ I M → ℝ, (∀ b, 0 ≤ a b) ∧
        ∑ b ∈ Bcat I M R x.1, a b ^ 2 ≤ ν * Sig / 4 ∧
        ∀ j < max x.2.1.length 1,
          OccBounds (Bcat I M R x.1) a
            (if x.2.2 then wordU I M h (x.2.1.take j) * wordU I M h (adjWord x.2.1) * Yin
             else wordU I M h (x.2.1.take j) * Yin) := by
  intro R h ν Sig k hk x Yin
  set pre := ((callList I M R r ord).take k).flatMap callImpl with hpre
  set cur : Word I M := if x.2.2 then adjWord x.2.1 ++ x.2.1 else x.2.1 with hcur
  set Wf := pre ++ cur with hWf
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : 0 ≤ h := div_nonneg (tau_nonneg I hI) hM0.le
  have hxmem : x ∈ callList I M R r ord := List.get_mem _ _
  refine ⟨aBound ((Wf.map (toCG I M h)).map CollGate.mat), fun b => aBound_nonneg _ b, ?_, ?_⟩
  · -- the sum bound
    set νN : ℕ := 2 * 7 ^ P.D + 4 with hνN
    have hνc : (νN : ℝ) = ν := by simp [hνN, ν]
    -- visits
    have hvis : ∀ b : Fin I.nT × Fin M, cnt b Wf ≤ νN := by
      intro b
      rw [hWf, cnt_append]
      have h1 : cnt b pre ≤ 2 * 5 ^ P.D := by
        refine (cnt_take_le I b _ k).trans ((cnt_callList b R r ord).trans ?_)
        exact Nat.mul_le_mul_left 2 (count_cubes (I := I) (I.term b.1) ord hord)
      have h2 : cnt b x.2.1 ≤ 1 := by
        obtain ⟨c, C, j, hw⟩ := mem_callList_winWord I M R r ord x hxmem
        rw [hw]
        exact cnt_fwdWord_le_one b _ _ _ (windowPeriods_nodup M r j)
      have h3 : cnt b cur ≤ 2 := by
        rw [hcur]
        split_ifs
        · rw [cnt_append, cnt_adjWord]; omega
        · omega
      have h4 : 5 ^ P.D ≤ 7 ^ P.D := Nat.pow_le_pow_left (by norm_num) _
      omega
    have hvis' : ∀ b : Fin I.nT × Fin M,
        (Wf.filter (fun y => decide ((y.1, y.2.1) = b))).length ≤ νN := by
      intro b
      rw [← List.countP_eq_length_filter]
      exact hvis b
    -- weights
    set S := (Bcat I M R x.1).map (Function.Embedding.subtype _) with hS
    have hwt : ((Wf.filter (fun y => decide ((y.1, y.2.1) ∈ S))).map
        (fun y => h * lamE I y.1)).sum ≤ Sig := by
      have e := regroup Wf S (fun b => h * lamE I b.1)
      simp only at e
      rw [e]
      have hlam0 : ∀ b : Fin I.nT × Fin M, 0 ≤ h * lamE I b.1 :=
        fun b => mul_nonneg hh (lamE_nonneg b.1)
      have s1 : ∑ b ∈ S, (cnt b Wf : ℝ) * (h * lamE I b.1) ≤ ∑ b ∈ S, (νN : ℝ) * (h * lamE I b.1) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hvis b) (hlam0 b)
      classical
      set E := Finset.univ.filter fun e : Fin I.nT => (I.term e).Retained ∧
        ∀ j, |owner (Rlen I) (I.term e) j - x.1 j| ≤ 3 with hE
      have hsub : S ⊆ E ×ˢ (Finset.univ : Finset (Fin M)) := by
        intro b hb
        rw [hS] at hb
        obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
        unfold Bcat at hb0
        have hb1 := (Finset.mem_filter.mp hb0).2
        rw [Finset.mem_product, hE, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, b0.2.2, hb1⟩, Finset.mem_univ _⟩
      have s2 : ∑ b ∈ S, lamE I b.1 ≤ M * ∑ e ∈ E, lamE I e := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => lamE_nonneg b.1).trans
          (le_of_eq ?_)
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
      have s3 := sum_lam_near hI x.1
      have hlamI := lam_nonneg I
      have htau := tau_nonneg I hI
      have h7 : ((7 * Rlen I : ℕ) : ℝ) ^ P.D ≤ (9 * (R : ℝ)) ^ P.D := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
        simp only [R] at this ⊢
        linarith
      have hhM : h * M = tau I := by
        simp only [h]; field_simp
      calc ∑ b ∈ S, (cnt b Wf : ℝ) * (h * lamE I b.1)
          ≤ ∑ b ∈ S, (νN : ℝ) * (h * lamE I b.1) := s1
        _ = (νN : ℝ) * h * ∑ b ∈ S, lamE I b.1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ ≤ (νN : ℝ) * h * (M * ∑ e ∈ E, lamE I e) :=
            mul_le_mul_of_nonneg_left s2 (mul_nonneg (Nat.cast_nonneg _) hh)
        _ = (νN : ℝ) * (h * M) * ∑ e ∈ E, lamE I e := by ring
        _ ≤ (νN : ℝ) * (h * M) * (lam I * ((7 * Rlen I : ℕ) : ℝ) ^ P.D) :=
            mul_le_mul_of_nonneg_left s3 (by rw [hhM]; positivity)
        _ ≤ (νN : ℝ) * (h * M) * (lam I * (9 * (R : ℝ)) ^ P.D) := by
            apply mul_le_mul_of_nonneg_left _ (by rw [hhM]; positivity)
            exact mul_le_mul_of_nonneg_left h7 hlamI
        _ = Sig := by
            simp only [Sig, ← hνc, hhM]; ring
    have hmain := sum_bound hI hh (Bcat I M R x.1) Wf νN Sig hvis' hwt
    rw [hνc] at hmain
    exact hmain
  · intro j _
    have hY : Yin = wordU I M h pre * E0 I M := rfl
    by_cases hx2 : x.2.2 = true
    · rw [if_pos hx2, hY]
      have e1 : wordU I M h (x.2.1.take j) * wordU I M h (adjWord x.2.1) * (wordU I M h pre * E0 I M) =
          wordU I M h (pre ++ adjWord x.2.1 ++ x.2.1.take j) * E0 I M := by
        rw [wordU_append, wordU_append]; simp only [Matrix.mul_assoc]
      rw [e1]
      have hW : pre ++ adjWord x.2.1 ++ x.2.1.take j ++ x.2.1.drop j = Wf := by
        rw [hWf, hcur, if_pos hx2, List.append_assoc, List.append_assoc, List.take_append_drop]
      have := occ_prefix (h := h) hI (Bcat I M R x.1) (pre ++ adjWord x.2.1 ++ x.2.1.take j)
        (x.2.1.drop j)
      rw [hW] at this
      exact this
    · rw [if_neg hx2, hY]
      have e1 : wordU I M h (x.2.1.take j) * (wordU I M h pre * E0 I M) =
          wordU I M h (pre ++ x.2.1.take j) * E0 I M := by
        rw [wordU_append]; simp only [Matrix.mul_assoc]
      rw [e1]
      have hW : pre ++ x.2.1.take j ++ x.2.1.drop j = Wf := by
        rw [hWf, hcur, if_neg hx2, List.append_assoc, List.take_append_drop]
      have := occ_prefix (h := h) hI (Bcat I M R x.1) (pre ++ x.2.1.take j) (x.2.1.drop j)
      rw [hW] at this
      exact this
