-- Prove2me | solution 2 for WeakCosmicCensorship.riemann_pullback_eq_connD_values
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T23:49:56.60442+00:00
-- url     : https://prove2.me/submissions/5a2d07f1-3816-4835-8feb-4106c7ef014b

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
import Definitions.hex_52.hex_8a.Def_wcc_Wmat

open Set Filter Topology StrongCosmicCensorship
open scoped Matrix
namespace WeakCosmicCensorship

lemma sum_rotate4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma sum6_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
      f A B E F D C)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          f A B C D E F := by
  rfl

def swap4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d a b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv swap4 _ _ (by intro x; rfl)

def perm4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.2.1, x.1)
  invFun x := (x.2.2.2, x.2.2.1, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_perm (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d b a := by
  simp only [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp perm4 _).symm

lemma sum_comm_inner {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

lemma sum_comm_34 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := sum_comm_inner f
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_comm

lemma sum_comm_234 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := sum_comm_34 f
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_comm

lemma pd3_const (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

lemma pd3_add (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y + g y) x = pd3 a f x + pd3 a g x := by
  have hfun : (fun y => f y + g y) = f + g := rfl
  simp only [hfun, pd3, fderiv_add hf hg, add_apply]

lemma pd3_sum {ι : Type*} {s : Finset ι} (a : Fin 3) (F : ι → Coords3 → ℝ) (x : Coords3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd3 a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd3 a (F i) x := by
  have hfun : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [hfun, pd3, fderiv_sum hF]
  simp [pd3]

lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hfun : (fun y => f y * g y) = f * g := rfl
  simp only [hfun, pd3, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

lemma pd3_comp (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring

lemma pd3_inducedMetric (c a b : Fin 3) (g : MetricField) (ι : Coords3 → Coords)
    (x : Coords3) (hι : DifferentiableAt ℝ ι x)
    (hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x))
    (hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x) :
    pd3 c (fun y => inducedMetric g ι y a b) x =
      ∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι
  have hterm : ∀ A B : Fin 4,
      DifferentiableAt ℝ (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  have hsum : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) (fun B _ => hterm A B)
    have hfun : (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b := by
      funext y
      simp
    rw [hfun]
    exact h
  simp only [inducedMetric, Matrix.of_apply]
  rw [pd3_sum (a := c) (F := fun A y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun A _ => hsum A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum (a := c) (F := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun B _ => hterm A B)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * jac34 ι y A a) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hj A a)) (hg := hj B b)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => jac34 ι y A a)
    (hf := hcomp A B) (hg := hj A a)]
  rw [pd3_comp (φ := fun z => g z A B) (ι := ι) (hφ := hg A B) (hι := hι)]
  ring

lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

lemma pd_congr {a : Fin 4} {f f' : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] f') :
    pd a f x = pd a f' x := by
  simp only [pd]
  rw [h.fderiv_eq]

lemma christoffel_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b c : Fin 4) : christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (a := b) (e d c), pd_congr (a := c) (e b d), pd_congr (a := d) (e b c)]
  ring

lemma pd3_pd3_comm (a b : Fin 3) (f : Coords3 → ℝ) (x : Coords3)
    (hf : ContDiffAt ℝ 2 f x) :
    pd3 a (fun y => pd3 b f y) x = pd3 b (fun y => pd3 a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 a) x)
  simp only [pd3, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir3 a) (dir3 b)

lemma pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp : ContDiffAt ℝ 2 ((fun v : Coords => v A) ∘ ι) x := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  exact pd3_pd3_comm a b (fun z => ι z A) x hf

lemma secondFundForm_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) :
    secondFundForm g ι n x a b = secondFundForm g ι n x b a := by
  have hS : ∀ A : Fin 4,
      (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b)
        = ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g A C D (ι x) * jac34 ι x C b * jac34 ι x D a := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
    rw [christoffel_symm hs hx A D C]
    ring
  simp only [secondFundForm, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_jac34_comm a b ι A x hι, hS A]

lemma inducedMetric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a b : Fin 3) :
    inducedMetric g ι x a b = inducedMetric g ι x b a := by
  simp only [inducedMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring



variable {G : Matrix (Fin 4) (Fin 4) ℝ} {J : Matrix (Fin 4) (Fin 3) ℝ} {n : Fin 4 → ℝ}
  {h : Matrix (Fin 3) (Fin 3) ℝ}

lemma minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 := by
  rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  rintro i -
  by_cases h : i = 0 <;> simp [h]

lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 minkowskiMatrix_det_ne_zero)

noncomputable def frameMap (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.mulVec J x.1 + x.2 • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c x := by
    simp [Matrix.mulVec_smul, smul_add, smul_smul]

lemma frameMap_apply (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) (c : Fin 3 → ℝ) (β : ℝ) :
    frameMap J n (c, β) = Matrix.mulVec J c + β • n := rfl

lemma dotProduct_normal_jac (hsym : Matrix.transpose G = G)
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0) (c : Fin 3 → ℝ) :
    dotProduct n (Matrix.mulVec G (Matrix.mulVec J c)) = 0 := by
  rw [Matrix.dotProduct_mulVec]
  have h1 : Matrix.vecMul n G = Matrix.mulVec G n := by
    rw [← Matrix.mulVec_transpose, hsym]
  rw [h1, Matrix.dotProduct_mulVec]
  have h2 : Matrix.vecMul (Matrix.mulVec G n) J
      = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) := by
    rw [Matrix.mulVec_transpose]
  rw [h2, Matrix.mulVec_mulVec, hnorm]
  simp

lemma frameMap_injective (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) :
    Function.Injective (frameMap J n) := by
  rintro ⟨c, β⟩ ⟨c', β'⟩ hcc
  have h0 : frameMap J n ((c, β) - (c', β')) = 0 := by
    rw [map_sub, hcc, sub_self]
  rw [frameMap_apply, Prod.fst_sub, Prod.snd_sub] at h0
  have hkey : dotProduct n (Matrix.mulVec G (Matrix.mulVec J (c - c')))
      + (β - β') * dotProduct n (Matrix.mulVec G n) = 0 := by
    have hc := congrArg (fun v => dotProduct n (Matrix.mulVec G v)) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hc
    simpa [smul_eq_mul] using hc
  rw [dotProduct_normal_jac hsym hnorm (c - c'), hunit] at hkey
  have hβ : β = β' := by linarith
  have hc : c = c' := by
    have hz : Matrix.mulVec J (c - c') = 0 := by
      have hzero : Matrix.mulVec J (c - c') + (β - β') • n = 0 := h0
      rw [sub_eq_zero.2 hβ, zero_smul, add_zero] at hzero
      exact hzero
    have h2 : Matrix.mulVec J (c - c') = Matrix.mulVec J 0 := by simp [hz]
    exact sub_eq_zero.1 (hJ h2)
  rw [hc, hβ]

lemma frame_span (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) (v : Fin 4 → ℝ) :
    ∃ (c : Fin 3 → ℝ) (β : ℝ), v = Matrix.mulVec J c + β • n := by
  have hinj := frameMap_injective hsym hJ hnorm hunit
  have hfr : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective (frameMap J n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨⟨c, β⟩, hc⟩ := hsurj v
  exact ⟨c, β, by rw [← hc, frameMap_apply]⟩

lemma mulVec_eq_zero_of_induced (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) {w : Fin 3 → ℝ} (hw : Matrix.mulVec h w = 0) :
    w = 0 := by
  have hGinj : Function.Injective (Matrix.mulVec G) :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
  have hy : Matrix.mulVec G (Matrix.mulVec J w) = 0 := by
    have hself : dotProduct (Matrix.mulVec G (Matrix.mulVec J w))
        (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
      obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit
        (Matrix.mulVec G (Matrix.mulVec J w))
      have h1 : dotProduct (Matrix.mulVec J c)
          (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        have hJt : Matrix.vecMul (Matrix.mulVec G (Matrix.mulVec J w)) J
            = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J w)) := by
          rw [Matrix.mulVec_transpose]
        rw [hJt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh, hw]
        simp
      have h2 : dotProduct n (Matrix.mulVec G (Matrix.mulVec J w)) = 0 :=
        dotProduct_normal_jac hsym hnorm w
      have h1' : dotProduct (Matrix.mulVec J c) (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h1
      have h2' : dotProduct n (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h2
      rw [hvc, add_dotProduct, smul_dotProduct, h1', h2']
      simp
    exact dotProduct_self_eq_zero.1 hself
  have hJw : Matrix.mulVec J w = 0 := hGinj (by rw [hy, Matrix.mulVec_zero])
  exact hJ (by rw [hJw, Matrix.mulVec_zero])

lemma inducedMetric_isUnit_det (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) : IsUnit h.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : Matrix.mulVec h (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (mulVec_eq_zero_of_induced hG hsym hJ hnorm hunit hh h0)

theorem inverse_eq_frame_decomposition (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) (hhG : IsUnit h.det) :
    G⁻¹ = J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n := by
  set X := J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n with hX
  have hXJ : ∀ c : Fin 3 → ℝ, Matrix.mulVec X (Matrix.mulVec G (Matrix.mulVec J c))
      = Matrix.mulVec J c := by
    intro c
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J c))
        = Matrix.mulVec h c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh]
    have hhinv : Matrix.mulVec h⁻¹ (Matrix.mulVec h c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul h hhG, Matrix.one_mulVec]
    rw [hJt, hhinv, dotProduct_normal_jac hsym hnorm c]
    simp
  have hXn : Matrix.mulVec X (Matrix.mulVec G n) = n := by
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) = 0 := by
      rw [Matrix.mulVec_mulVec, hnorm]
    rw [hJt, hunit]
    simp
  have hleft : X * G = 1 := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit v
    rw [hvc, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hXJ c, hXn, Matrix.one_mulVec]
  exact Matrix.inv_eq_left_inv hleft




variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}

lemma gip_eq_dotProduct (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x u v = dotProduct u (Matrix.mulVec (g x) v) := by
  simp only [gip, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma inducedMetric_eq_mul (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x := by
  ext a b
  simp only [inducedMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_assoc, mul_comm]

lemma mulVec_transpose_mul_eq_zero {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) :
    Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) = 0 := by
  funext b
  show Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) b = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← hnorm b]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [metric_symm hs hx i k]
  ring

theorem ginv_eq_inducedMetric_sub {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    ginv g (ι x) = jac34 ι x * (inducedMetric g ι x)⁻¹ * Matrix.transpose (jac34 ι x)
      - Matrix.vecMulVec (n x) (n x) := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  have hh : inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x :=
    inducedMetric_eq_mul g ι x
  have hhG : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' hh
  exact inverse_eq_frame_decomposition hsym hJ hnorm' hunit' hh hhG




variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}

lemma ginv_symm (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have ht : Matrix.transpose (ginv g x) = ginv g x := by
    rw [ginv, Matrix.transpose_nonsing_inv, hsym]
  have hde := congrFun (congrFun ht d) e
  simpa [Matrix.transpose_apply] using hde.symm

lemma sum_ginv_mul_metric (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h := Matrix.nonsing_inv_mul (g x) hG
  have hdc := congrFun (congrFun h d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_christoffel_mul_metric (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := by
    intro d
    rw [← sum_ginv_mul_metric hs hx d c]
    exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm hs hx e d]
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

lemma pd_metric_eq_christoffel (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr ?_
    filter_upwards [hs.isOpen.mem_nhds hx] with z hz
    exact metric_symm hs hz c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b := by
    exact Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric hs hx a b c, h2, sum_christoffel_mul_metric hs hx a c b,
    hbc]
  ring

lemma pd3_metric_eq_christoffel (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel hs hx E a b]




variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}

lemma secondFundForm_eq_connD (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * n x B := rfl

lemma jac34_differentiableAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 2 ι x)
    (A : Fin 4) (a : Fin 3) : DifferentiableAt ℝ (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have happ : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z : Coords3 => ι z A) y (dir3 a)) x :=
    hd.clm_apply (differentiableAt_const (dir3 a))
  simpa [jac34, pd3] using happ

lemma pd3_metric_matrix (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (c : Fin 3) :
    Matrix.of (fun A B => pd3 c (fun y => g (ι y) A B) x)
      = Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x := by
  ext A B
  simp only [Matrix.of_apply]
  rw [pd3_metric_eq_christoffel hs ι x hx hι A B c]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Wmat, Matrix.of_apply]
  have hL : (∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
        + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F) * jac34 ι x E c)
      = (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
        + ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hL]
  have h1 : (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
      = ∑ F : Fin 4, (∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c) * g (ι x) F B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun E _ => by ring
  have h2 : (∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c)
      = ∑ F : Fin 4, g (ι x) A F * ∑ E : Fin 4, christoffel g F E B (ι x) * jac34 ι x E c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  rw [h1, h2]

lemma connD_unfold (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connD g ι c a A x
      = pd3 c (fun y => jac34 ι y A a) x + (Wmat g ι c x * jac34 ι x) A a := by
  have h2 : (Wmat g ι c x * jac34 ι x) A a
      = ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a := by
    simp only [Wmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [connD, ← h2]

lemma sum_mul_jac34 (ι : Coords3 → Coords) (x : Coords3) (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, Y A B * jac34 ι x A a * jac34 ι x B b
      = (Matrix.transpose (jac34 ι x) * Y * jac34 ι x) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_first (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * (W * jac34 ι x) A a * jac34 ι x B b := by
  have hL : (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, (W * jac34 ι x) A a * G A B * jac34 ι x B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma sum_connD_second (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * jac34 ι x A a * (W * jac34 ι x) B b := by
  have hL : (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, jac34 ι x A a * G A B * (W * jac34 ι x) B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

lemma pd3_inducedMetric_eq_connD (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (c a b : Fin 3) :
    pd3 c (fun y => inducedMetric g ι y a b) x
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by simp)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x :=
    fun A A' => jac34_differentiableAt hι A A'
  rw [pd3_inducedMetric c a b g ι x hιd hg hj]
  have hcomp : ∀ A B : Fin 4, (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c)
      = pd3 c (fun y => g (ι y) A B) x := fun A B =>
    (pd3_comp c (fun z => g z A B) ι x (hg A B) hιd).symm
  have hM : ∀ A B : Fin 4, pd3 c (fun y => g (ι y) A B) x
      = (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) A B := by
    intro A B
    have h := congrFun (congrFun (pd3_metric_matrix hs hx hιd c) A) B
    simpa [Matrix.of_apply] using h
  have hS1 : (∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b)
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b := by
    simp only [hcomp, hM]
    rw [sum_mul_jac34 ι x
      (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) a b]
    have hmat : Matrix.transpose (jac34 ι x) *
        (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) *
          jac34 ι x
        = Matrix.transpose (Wmat g ι c x * jac34 ι x) * g (ι x) * jac34 ι x
          + Matrix.transpose (jac34 ι x) * g (ι x) * (Wmat g ι c x * jac34 ι x) := by
      rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, sum_connD_first ι x (Wmat g ι c x) (g (ι x)) a b,
      sum_connD_second ι x (Wmat g ι c x) (g (ι x)) a b]
  have hS2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
          + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b
          + ∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b)
        + (∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + ∑ A : Fin 4, ∑ B : Fin 4,
                g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
    simp only [connD_unfold, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [hS1, hS2, ← hT]

lemma connD_symm (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm hs hx A D C]
  ring

lemma sum_metric_swap (hs : IsSpacetime U g) (ι : Coords3 → Coords) {x : Coords3}
    (hx : ι x ∈ U) (f j : Fin 4 → ℝ) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (f A * j B)
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (j A * f B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

lemma gauss_secondFundForm (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (a b d : Fin 3) :
    2 * ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = pd3 a (fun y => inducedMetric g ι y b d) x
        + pd3 b (fun y => inducedMetric g ι y a d) x
        - pd3 d (fun y => inducedMetric g ι y a b) x := by
  rw [pd3_inducedMetric_eq_connD hs ι x hx hι a b d,
    pd3_inducedMetric_eq_connD hs ι x hx hι b a d,
    pd3_inducedMetric_eq_connD hs ι x hx hι d a b]
  have hs1 : ∀ A : Fin 4, connD g ι b a A x = connD g ι a b A x :=
    fun A => connD_symm hs hx hι b a A
  have hs2 : ∀ A : Fin 4, connD g ι d a A x = connD g ι a d A x :=
    fun A => connD_symm hs hx hι d a A
  have hs3 : ∀ A : Fin 4, connD g ι d b A x = connD g ι b d A x :=
    fun A => connD_symm hs hx hι d b A
  simp only [hs1, hs2, hs3, mul_add, Finset.sum_add_distrib]
  rw [sum_metric_swap hs ι hx (fun A => connD g ι a d A x) (fun B => jac34 ι x B b)]
  ring

lemma pd3_congr {a : Fin 3} {f f' : Coords3 → ℝ} {x : Coords3} (h : f =ᶠ[𝓝 x] f') :
    pd3 a f x = pd3 a f' x := by
  simp only [pd3]
  rw [h.fderiv_eq]

lemma inducedMetric_isUnit_det_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    IsUnit (inducedMetric g ι x).det := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  exact inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' (inducedMetric_eq_mul g ι x)

lemma sum_ginv3_mul_inducedMetric {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (d e : Fin 3) :
    ∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c
      = if d = e then 1 else 0 := by
  have hh : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have h := Matrix.mul_nonsing_inv (inducedMetric g ι x) hh
  have hde := congrFun (congrFun h d) e
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hde

lemma christoffel3_contract {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
  have h1 : ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x)) *
          inducedMetric g ι x d c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [christoffel3]
    ring
  have h2 : (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)) *
        inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x) := by
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : (1 / 2 : ℝ) * ∑ e : Fin 3,
        (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    have hdelta : ∀ e : Fin 3, (∑ c : Fin 3,
        ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) = if d = e then 1 else 0 :=
      fun e => sum_ginv3_mul_inducedMetric hs ι n x hx himm hnorm hunit d e
    simp only [hdelta]
    congr 1
    simp [Finset.sum_ite_eq]
  exact h1.trans (h2.trans h3)

theorem gauss_relation {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  have h2 := gauss_secondFundForm hs ι x hx hι a b d
  have hcc := christoffel3_contract hs ι n x hx himm hnorm hunit a b d
  have hsym1 : ∀ c : Fin 3, inducedMetric g ι x c d = inducedMetric g ι x d c :=
    fun c => inducedMetric_symm hs ι x hx c d
  have hR : (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    rw [← hcc]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym1 c]
  have hsym2 : pd3 a (fun y => inducedMetric g ι y b d) x
      = pd3 a (fun y => inducedMetric g ι y d b) x := by
    refine pd3_congr ?_
    have hcont : ContinuousAt ι x := ContDiffAt.continuousAt hι
    filter_upwards [hcont.eventually_mem (hs.isOpen.mem_nhds hx)] with y hy
    exact inducedMetric_symm hs ι y hy b d
  rw [hR, ← hsym2]
  linarith

lemma secondFundForm_eq_neg_gip (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -gip g (ι x) (fun A => connD g ι a b A x) (n x) := by
  rw [secondFundForm_eq_connD]
  simp only [gip]

lemma vec_eq_frame_sum {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (w : Fin 4 → ℝ) :
    w = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
        - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w) = w := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have hmain : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w)
      = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
            (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
          - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
    rw [h3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    simp
  rw [← hmain]
  exact h4.symm

lemma gauss_formula {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x
      = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
        + secondFundForm g ι n x a b * n x A := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  set v : Fin 4 → ℝ := fun A => connD g ι a b A x with hv
  set cc : Fin 3 → ℝ := fun c => christoffel3 (inducedMetric g ι) c a b x with hcc
  -- the ambient metric contracted with the normal and the Jacobian columns
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)
      = Matrix.mulVec (inducedMetric g ι x) cc := by
    funext e
    have hgr := gauss_relation hs ι n x hx hι himm hnorm hunit a b e
    have hL : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * v j))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (v j * jac34 ι x i e) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    have hR : (∑ i : Fin 3,
          inducedMetric g ι x e i * christoffel3 (inducedMetric g ι) i a b x)
        = ∑ i : Fin 3,
            christoffel3 (inducedMetric g ι) i a b x * inducedMetric g ι x i e := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inducedMetric_symm hs ι x hx e i]
      ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcc]
    rw [hL, hR, ← hgr]
  -- the induced inverse undoes the induced metric
  have h2 : Matrix.mulVec (ginv3 (inducedMetric g ι) x)
      (Matrix.mulVec (inducedMetric g ι x) cc) = cc := by
    rw [Matrix.mulVec_mulVec, ginv3,
      Matrix.nonsing_inv_mul (inducedMetric g ι x) hhdet, Matrix.one_mulVec]
  -- the explicit inverse of the ambient metric
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v) = v := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  -- the normal component is minus the second fundamental form
  have hvn : dotProduct (n x) (Matrix.mulVec (g (ι x)) v)
      = - secondFundForm g ι n x a b := by
    rw [secondFundForm_eq_connD, neg_neg]
    have hL : (∑ i : Fin 4, n x i * (∑ j : Fin 4, g (ι x) i j * connD g ι a b j x))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (connD g ι a b j x * n x i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    simp only [dotProduct, Matrix.mulVec, hv]
    rw [hL]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hvec : (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
        (Matrix.mulVec (g (ι x)) v)) A
      = n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
    rw [Matrix.vecMulVec_mulVec]
    simp
  -- the tangential part is the induced connection
  have hJ : (Matrix.mulVec
        (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) v)) A
      = (Matrix.mulVec (jac34 ι x) cc) A := by
    have e1 : Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)))
        = Matrix.mulVec
          (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← e1, h1, h2]
  calc connD g ι a b A x
      = v A := by rw [hv]
    _ = (Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v)) A := by rw [h4]
    _ = (Matrix.mulVec (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
            (Matrix.mulVec (g (ι x)) v)) A
          - (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
              (Matrix.mulVec (g (ι x)) v)) A := by
          rw [h3, Matrix.sub_mulVec, Pi.sub_apply]
    _ = (Matrix.mulVec (jac34 ι x) cc) A
          - n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
          rw [hJ, hvec]
    _ = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
          + secondFundForm g ι n x a b * n x A := by
          rw [hvn]
          have hsum : (Matrix.mulVec (jac34 ι x) cc) A
              = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c := by
            simp only [Matrix.mulVec, dotProduct, hcc]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hsum]
          ring

lemma gip_smul (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x (c • u) v = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gip_smul_right (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x u (c • v) = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma normal_eq_smul {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n n' : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1)
    (hnorm' : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n' x A * jac34 ι x B b = 0)
    (hunit' : gip g (ι x) (n' x) (n' x) = -1) :
    ∃ c : ℝ, c * c = 1 ∧ n' x = c • n x := by
  -- a second normal has no tangential component
  have horth : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) (n' x))
      = 0 := by
    funext e
    have hcon : (Matrix.mulVec (Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) (n' x))) e
        = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n' x A * jac34 ι x B e := by
      have hl : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * n' x j))
          = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (n' x j * jac34 ι x i e) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [metric_symm hs hx j i]
        ring
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hl]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hcon]
    simpa using hnorm' e
  have hexp := vec_eq_frame_sum hs ι n x hx himm hnorm hunit (n' x)
  rw [horth] at hexp
  have hz1 : Matrix.mulVec (ginv3 (inducedMetric g ι) x) (0 : Fin 3 → ℝ) = 0 := by simp
  have hz2 : Matrix.mulVec (jac34 ι x) (0 : Fin 3 → ℝ) = 0 := by simp
  rw [hz1, hz2] at hexp
  set c : ℝ := -(dotProduct (n x) (Matrix.mulVec (g (ι x)) (n' x))) with hc
  have hrep : n' x = c • n x := by
    rw [hc]
    simpa using hexp
  refine ⟨c, ?_, hrep⟩
  have hnn : gip g (ι x) (n' x) (n' x) = c * c * gip g (ι x) (n x) (n x) := by
    rw [hrep, gip_smul, gip_smul_right]
    ring
  rw [hunit, hunit'] at hnn
  linarith

noncomputable def frameAug (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B => if h : (B : ℕ) < 3 then jac34 ι x A ⟨B, h⟩ else v A

lemma frameAug_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    frameAug ι x v A (Fin.last 3) = v A := by
  simp [frameAug]

lemma frameAug_castSucc (ι : Coords3 → Coords) (x : Coords3) (v : Coords)
    (A : Fin 4) (j : Fin 3) :
    frameAug ι x v A (Fin.castSucc j) = jac34 ι x A j := by
  simp [frameAug]

lemma succAbove_last_eq (j : Fin 3) :
    (Fin.last 3 : Fin 4).succAbove j = Fin.castSucc j :=
  Fin.succAbove_of_castSucc_lt _ _ (by
    show (Fin.castSucc j : Fin 4) < (Fin.last 3 : Fin 4)
    exact j.isLt)

lemma frameAug_submatrix_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    (frameAug ι x v).submatrix A.succAbove (Fin.last 3).succAbove
      = (frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove := by
  ext i j
  simp only [Matrix.submatrix_apply, succAbove_last_eq, frameAug_castSucc]

noncomputable def cofactor (ι : Coords3 → Coords) (x : Coords3) (A : Fin 4) : ℝ :=
  (-1) ^ ((A : ℕ) + 3) *
    Matrix.det ((frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove)

theorem det_frameAug_eq_sum (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix.det (frameAug ι x v) = ∑ A : Fin 4, cofactor ι x A * v A := by
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [frameAug_last, frameAug_submatrix_last, cofactor,
    show ((A : ℕ) + ((Fin.last 3 : Fin 4) : ℕ)) = (A : ℕ) + 3 from rfl]
  ring

noncomputable def cofNormal (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) : Coords :=
  Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)

lemma gip_eq_mulVec {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (m v : Coords) :
    gip g (ι x) m v = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b := by
  have h1 : ∀ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a)
      = Matrix.mulVec (g (ι x)) m b := by
    intro b
    rw [show Matrix.mulVec (g (ι x)) m b = ∑ a : Fin 4, g (ι x) b a * m a from rfl]
    exact Finset.sum_congr rfl fun a _ => by rw [metric_symm hs hx a b]
  rw [gip]
  calc ∑ a : Fin 4, ∑ b : Fin 4, g (ι x) a b * m a * v b
      = ∑ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a) * v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    _ = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b :=
        Finset.sum_congr rfl fun b _ => by rw [h1 b]

lemma gip_cofNormal {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (v : Coords) :
    gip g (ι x) (cofNormal g ι x) v = ∑ A : Fin 4, cofactor ι x A * v A := by
  have hunit : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hmul : Matrix.mulVec (g (ι x))
        (Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)) = fun A => cofactor ι x A := by
    rw [Matrix.mulVec_mulVec, ginv, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [gip_eq_mulVec hs ι x hx]
  rw [show cofNormal g ι x = Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A) from rfl,
    hmul]

lemma sum_mul_const_right {f : Fin 4 → Fin 4 → ℝ} (c : ℝ) (u : Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, f A B * (c * u B))
      = c * ∑ A : Fin 4, ∑ B : Fin 4, f A B * u B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma secondFundForm_smul (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : ℝ) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι (fun y => c • n y) x a b = c * secondFundForm g ι n x a b := by
  simp only [secondFundForm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_mul_const_right c (fun B => n x B)]
  ring

lemma cofNormal_orth {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a : Fin 3) :
    gip g (ι x) (cofNormal g ι x) (fun A => jac34 ι x A a) = 0 := by
  rw [gip_cofNormal hs ι x hx]
  rw [← det_frameAug_eq_sum]
  refine Matrix.det_zero_of_column_eq (i := Fin.castSucc a) (j := Fin.last 3) ?_ ?_
  · intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro k
    rw [frameAug_castSucc, frameAug_last]

lemma connD_gip_jac {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * jac34 ι x B d
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  simpa only [mul_assoc] using gauss_relation hs ι n x hx hι himm hnorm hunit a b d

lemma riemann_derivative_contraction_component (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (E : Fin 4) (b c d : Fin 3) :
    (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (pd C (christoffel g E D B) (ι x) -
        pd D (christoffel g E C B) (ι x))
        * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (∑ B : Fin 4, ∑ D : Fin 4,
          jac34 ι x B b * jac34 ι x D d *
            pd3 c (fun y => christoffel g E D B (ι y)) x)
        - (∑ B : Fin 4, ∑ C : Fin 4,
            jac34 ι x B b * jac34 ι x C c *
              pd3 d (fun y => christoffel g E C B (ι y)) x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
            pd C (christoffel g E D B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := by
      refine Finset.sum_congr rfl fun B _ => ?_
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    have hfac : (∑ C : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x D d *
            (∑ C : Fin 4,
              pd C (christoffel g E D B) (ι x) * jac34 ι x C c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hfac, (pd3_comp c (christoffel g E D B) ι x (hΓ E D B) hιd).symm]
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            pd D (christoffel g E C B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfac : (∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x C c *
            (∑ D : Fin 4,
              pd D (christoffel g E C B) (ι x) * jac34 ι x D d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hfac, (pd3_comp d (christoffel g E C B) ι x (hΓ E C B) hιd).symm]

lemma riemann_derivative_contraction (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)) := by
  have hcomp := riemann_derivative_contraction_component (g := g) (ι := ι) (x := x)
    hx hι hΓ
  have hL : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ e : Fin 4,
          g (ι x) A e * jac34 ι x A a *
            (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
              (pd C (christoffel g e D B) (ι x) -
                pd D (christoffel g e C B) (ι x))
                * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d) := by
    simp only [Finset.sum_mul]
    rw [sum_comm_234 (fun A B C D e =>
      (g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)]
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [hL]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hcomp e b c d]

lemma connD_sub_pd3 (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (c a : Fin 3) (A : Fin 4) :
    connD g ι c a A x - pd3 c (fun y => jac34 ι y A a) x
      = (Wmat g ι c x * jac34 ι x) A a := by
  rw [connD_unfold]
  ring

lemma quadratic_rhs_matrix (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ E : Fin 4,
      g (ι x) A E * jac34 ι x A a *
        ((∑ F : Fin 4,
            Wmat g ι c x E F *
              (connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x))
          - (∑ F : Fin 4,
              Wmat g ι d x E F *
                (connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x))))
      = (Matrix.transpose (jac34 ι x) * g (ι x) *
          ((Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) *
            jac34 ι x)) a b := by
  have h1 : ∀ F : Fin 4,
      connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x
        = (Wmat g ι d x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι d b F
  have h2 : ∀ F : Fin 4,
      connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x
        = (Wmat g ι c x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι c b F
  simp only [h1, h2]
  have hWc : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι c x E F *
        (Wmat g ι d x * jac34 ι x) F b)
        = (Wmat g ι c x * (Wmat g ι d x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  have hWd : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι d x E F *
        (Wmat g ι c x * jac34 ι x) F b)
        = (Wmat g ι d x * (Wmat g ι c x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  simp only [hWc, hWd]
  rw [← Matrix.mul_assoc (Wmat g ι c x) (Wmat g ι d x) (jac34 ι x)]
  rw [← Matrix.mul_assoc (Wmat g ι d x) (Wmat g ι c x) (jac34 ι x)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← sum_connD_second ι x (Wmat g ι c x * Wmat g ι d x) (g (ι x)) a b]
  rw [← sum_connD_second ι x (Wmat g ι d x * Wmat g ι c x) (g (ι x)) a b]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]

lemma sum3_rot (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := by
  have h1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, f a b c :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  exact h1.trans Finset.sum_comm

lemma sum_jac_christoffel (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = (Wmat g ι c x * Wmat g ι d x) e B := by
  calc (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = ∑ C : Fin 4, ∑ D : Fin 4, ∑ f : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
          rw [Finset.mul_sum]
    _ = ∑ f : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        sum3_rot (fun C D f => jac34 ι x C c * jac34 ι x D d *
          (christoffel g e C f (ι x) * christoffel g f D B (ι x)))
    _ = ∑ f : Fin 4,
          (∑ C : Fin 4, christoffel g e C f (ι x) * jac34 ι x C c) *
            (∑ D : Fin 4, christoffel g f D B (ι x) * jac34 ι x D d) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
    _ = ∑ f : Fin 4, Wmat g ι c x e f * Wmat g ι d x f B := by
        simp only [Wmat, Matrix.of_apply]
    _ = (Wmat g ι c x * Wmat g ι d x) e B := (Matrix.mul_apply).symm

lemma sum2_swap (f : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, f a b) = ∑ a : Fin 4, ∑ b : Fin 4, f b a := by
  rw [Finset.sum_comm]

lemma sum_jac_christoffel_sub (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) e B := by
  have hsplit : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
        - ∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
      = (Wmat g ι d x * Wmat g ι c x) e B := by
    rw [sum2_swap (fun C D => jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))]
    rw [← sum_jac_christoffel (c := d) (d := c) (e := e) (B := B)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
  rw [hsplit, Matrix.sub_apply, sum_jac_christoffel c d e B, h2]

lemma quadratic_lhs_entry (a b c d : Fin 3) (A B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, ∑ e : Fin 4,
      g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) A B
          * jac34 ι x A a * jac34 ι x B b := by
  rw [sum3_rot (fun C D e => g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)]
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : (∑ C : Fin 4, ∑ D : Fin 4,
        g (ι x) A e *
          ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
           (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
          * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = g (ι x) A e * jac34 ι x A a * jac34 ι x B b *
          (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
            ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
             (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [h, sum_jac_christoffel_sub c d e B]
  ring

lemma quadratic_lhs_matrix (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (Matrix.transpose (jac34 ι x) * (g (ι x) *
          (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) *
            jac34 ι x) a b := by
  rw [← sum_mul_jac34 ι x
    (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) a b]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    quadratic_lhs_entry a b c d A B

lemma riemann_quadratic_contraction (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ F : Fin 4,
                Wmat g ι c x E F *
                  (connD g ι d b F x -
                    pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  rw [quadratic_lhs_matrix hx hι a b c d, quadratic_rhs_matrix hx hι a b c d]
  simp only [Matrix.mul_assoc]

lemma riemann_pullback_eq_connD_values (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  have hexp : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
      = (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          (∑ e : Fin 4, g (ι x) A e *
            (pd C (christoffel g e D B) (ι x) -
              pd D (christoffel g e C B) (ι x)))
            * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * jac34 ι x D d)
        + (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            (∑ e : Fin 4, g (ι x) A e *
              ((∑ f : Fin 4,
                  christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
                (∑ f : Fin 4,
                  christoffel g e D f (ι x) * christoffel g f C B (ι x))))
              * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d) := by
    simp only [riemannLower, riemann, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, add_mul,
      sub_mul]
    ring
  rw [hexp, riemann_derivative_contraction hx hι hΓ a b c d,
    riemann_quadratic_contraction hx hι a b c d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  ring

end WeakCosmicCensorship

open WeakCosmicCensorship

theorem solution {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := riemann_pullback_eq_connD_values hs hx hι hΓ a b c d
