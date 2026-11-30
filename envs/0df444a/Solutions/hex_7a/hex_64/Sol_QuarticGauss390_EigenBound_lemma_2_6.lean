-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:19:56.750404+00:00
-- url     : https://prove2.me/submissions/11621bc1-4d44-4de2-95bb-c3101d1169ea

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments


open Matrix

namespace QG390L26
open QuarticGauss390.EigenBound

lemma orth_mul_transpose {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) : O * Oᵀ = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hO
  simpa [star_eq_conjTranspose] using this

lemma rot_herm {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a : Fin (2 * n)) :
    (rotMajorana C O a).IsHermitian := by
  unfold rotMajorana
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, (C.herm i).eq]
  simp

lemma rot_anticomm {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    rotMajorana C O a * rotMajorana C O b + rotMajorana C O b * rotMajorana C O a =
      if a = b then (2 : ℂ) • (1 : Op n) else 0 := by
  unfold rotMajorana
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  have key : (∑ x, ∑ y, ((O a y : ℂ) * (O b x : ℂ)) • (C.c y * C.c x)) +
      (∑ x, ∑ y, ((O b y : ℂ) * (O a x : ℂ)) • (C.c y * C.c x)) =
      ∑ i, ∑ j, ((O a i : ℂ) * (O b j : ℂ)) • (C.c i * C.c j + C.c j * C.c i) := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
  refine key.trans ?_
  have h2 : ∀ i, (∑ j, ((O a i : ℂ) * (O b j : ℂ)) • (C.c i * C.c j + C.c j * C.c i)) =
      ((O a i : ℂ) * (O b i : ℂ) * 2) • (1 : Op n) := by
    intro i
    simp only [C.anticomm i, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      smul_smul]
  rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.sum_smul]
  have hOO := congrFun (congrFun (orth_mul_transpose hO) a) b
  simp only [mul_apply, transpose_apply, one_apply] at hOO
  have : (∑ i, (O a i : ℂ) * (O b i : ℂ) * 2) = if a = b then 2 else 0 := by
    rw [← Finset.sum_mul]
    have : (∑ i, (O a i : ℂ) * (O b i : ℂ)) = ((∑ i, O a i * O b i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hOO]; split_ifs <;> simp
  rw [this]; split_ifs <;> simp

/-- The rotated Majoranas `c̃_a = ∑ O_ai c_i` of an orthogonal `O` form a CAR system. -/
noncomputable def rotCAR {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) : CAR n where
  c := rotMajorana C O
  herm := rot_herm C O
  anticomm := rot_anticomm C O hO

lemma rotCAR_c {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a : Fin (2 * n)) :
    (rotCAR C O hO).c a = rotMajorana C O a := rfl

end QG390L26

open Matrix Complex

namespace QG390L26
open QuarticGauss390.EigenBound

variable {n : ℕ}

def partner (a : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by
    have := a.isLt; split_ifs <;> omega⟩

lemma partner_val (a : Fin (2 * n)) :
    (partner a).val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := rfl

lemma partner_partner (a : Fin (2 * n)) : partner (partner a) = a := by
  ext; simp only [partner_val]; split_ifs <;> omega

lemma partner_ne (a : Fin (2 * n)) : partner a ≠ a := by
  intro h; have := congrArg Fin.val h; rw [partner_val] at this; split_ifs at this <;> omega

lemma partner_ne' (a : Fin (2 * n)) : a ≠ partner a := (partner_ne a).symm

noncomputable def sg (a : Fin (2 * n)) : ℝ := if a.val % 2 = 0 then 1 else -1

lemma sg_partner (a : Fin (2 * n)) : sg (partner a) = - sg a := by
  unfold sg; rw [partner_val]; split_ifs <;> first | (exfalso; omega) | norm_num

lemma sg_sq (a : Fin (2 * n)) : sg a * sg a = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma partner_eq_iff (a b : Fin (2 * n)) : partner a = b ↔ a = partner b := by
  constructor
  · rintro rfl; rw [partner_partner]
  · rintro rfl; rw [partner_partner]

lemma anti' (D : CAR n) (x y : Fin (2 * n)) :
    D.c x * D.c y + D.c y * D.c x = (if x = y then (2 : ℂ) else 0) • (1 : Op n) := by
  rw [D.anticomm]; split_ifs <;> simp

noncomputable def uOp (D : CAR n) (a : Fin (2 * n)) : Op n :=
  (1 / 2 : ℂ) • (D.c a + (I * (sg a : ℂ)) • D.c (partner a))

noncomputable def vOp (D : CAR n) (a : Fin (2 * n)) : Op n :=
  (1 / 2 : ℂ) • (D.c a - (I * (sg a : ℂ)) • D.c (partner a))

noncomputable def sc (a b : Fin (2 * n)) : ℂ :=
  (if a = b then 1 else 0) + I * (if b = partner a then (sg a : ℂ) else 0)

lemma c_eq_uv (D : CAR n) (a : Fin (2 * n)) : D.c a = uOp D a + vOp D a := by
  unfold uOp vOp; module

lemma uOp_conjT (D : CAR n) (a : Fin (2 * n)) : (uOp D a)ᴴ = vOp D a := by
  unfold uOp vOp
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, (D.herm _).eq, (D.herm _).eq]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [this]; module

lemma vOp_conjT (D : CAR n) (a : Fin (2 * n)) : (vOp D a)ᴴ = uOp D a := by
  rw [← uOp_conjT, conjTranspose_conjTranspose]

lemma sum_sc (a : Fin (2 * n)) (f : Fin (2 * n) → ℂ) :
    ∑ c, sc a c * f c = f a + I * (sg a : ℂ) * f (partner a) := by
  simp only [sc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_assoc,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pp_iff (a b : Fin (2 * n)) : partner a = partner b ↔ a = b := by
  constructor
  · intro h; have := congrArg partner h; simpa [partner_partner] using this
  · rintro rfl; rfl

lemma scal_uv (a b : Fin (2 * n)) :
    (1 / 4 : ℂ) * ((if a = b then 2 else 0) - (I * (sg b : ℂ)) * (if a = partner b then 2 else 0)
      + (I * (sg a : ℂ)) * (if partner a = b then 2 else 0)
      - (I * (sg a : ℂ)) * (I * (sg b : ℂ)) * (if partner a = partner b then 2 else 0)) = sc a b := by
  unfold sc
  have h' : ((sg a : ℂ) * (sg a : ℂ)) = 1 := by exact_mod_cast sg_sq a
  by_cases h1 : a = b
  · subst h1
    simp only [if_true, partner_ne' a, if_false, partner_ne a]
    linear_combination (-(1/2:ℂ) * (sg a:ℂ) * (sg a:ℂ)) * Complex.I_sq + (1/2:ℂ) * h'
  · by_cases h2 : b = partner a
    · subst h2
      have h4 : ¬ partner a = a := partner_ne a
      simp only [partner_partner, h1, h4, if_true, if_false, sg_partner]
      push_cast; ring
    · have h3 : ¬ a = partner b := by intro h; apply h2; rw [h, partner_partner]
      have h4 : ¬ partner a = b := fun h => h2 h.symm
      have h5 : ¬ partner a = partner b := by rw [pp_iff]; exact h1
      simp [h1, h2, h3, h4, h5]

lemma scal_vv (a b : Fin (2 * n)) :
    (1 / 4 : ℂ) * ((if a = b then 2 else 0) - (I * (sg b : ℂ)) * (if a = partner b then 2 else 0)
      - (I * (sg a : ℂ)) * (if partner a = b then 2 else 0)
      + (I * (sg a : ℂ)) * (I * (sg b : ℂ)) * (if partner a = partner b then 2 else 0)) = 0 := by
  have h' : ((sg a : ℂ) * (sg a : ℂ)) = 1 := by exact_mod_cast sg_sq a
  by_cases h1 : a = b
  · subst h1
    simp only [if_true, partner_ne' a, if_false, partner_ne a]
    linear_combination ((1/2:ℂ) * (sg a:ℂ) * (sg a:ℂ)) * Complex.I_sq + (-(1/2:ℂ)) * h'
  · by_cases h2 : b = partner a
    · subst h2
      have h4 : ¬ partner a = a := partner_ne a
      simp only [partner_partner, h1, h4, if_true, if_false, sg_partner]
      push_cast; ring
    · have h3 : ¬ a = partner b := by intro h; apply h2; rw [h, partner_partner]
      have h4 : ¬ partner a = b := fun h => h2 h.symm
      have h5 : ¬ partner a = partner b := by rw [pp_iff]; exact h1
      simp [h1, h2, h3, h4, h5]

lemma anti_uv (D : CAR n) (a b : Fin (2 * n)) :
    uOp D a * vOp D b + vOp D b * uOp D a = sc a b • (1 : Op n) := by
  have e : uOp D a * vOp D b + vOp D b * uOp D a = (1 / 4 : ℂ) •
      ((D.c a * D.c b + D.c b * D.c a)
       - (I * (sg b : ℂ)) • (D.c a * D.c (partner b) + D.c (partner b) * D.c a)
       + (I * (sg a : ℂ)) • (D.c (partner a) * D.c b + D.c b * D.c (partner a))
       - ((I * (sg a : ℂ)) * (I * (sg b : ℂ))) •
          (D.c (partner a) * D.c (partner b) + D.c (partner b) * D.c (partner a))) := by
    simp only [uOp, vOp, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  rw [e, anti', anti', anti', anti', ← scal_uv a b]
  module

lemma anti_vv (D : CAR n) (a b : Fin (2 * n)) :
    vOp D a * vOp D b + vOp D b * vOp D a = 0 := by
  have e : vOp D a * vOp D b + vOp D b * vOp D a = (1 / 4 : ℂ) •
      ((D.c a * D.c b + D.c b * D.c a)
       - (I * (sg b : ℂ)) • (D.c a * D.c (partner b) + D.c (partner b) * D.c a)
       - (I * (sg a : ℂ)) • (D.c (partner a) * D.c b + D.c b * D.c (partner a))
       + ((I * (sg a : ℂ)) * (I * (sg b : ℂ))) •
          (D.c (partner a) * D.c (partner b) + D.c (partner b) * D.c (partner a))) := by
    simp only [vOp, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  rw [e, anti', anti', anti', anti']
  have : ∀ X : Op n, (1 / 4 : ℂ) • ((if a = b then (2:ℂ) else 0) • X -
      (I * (sg b : ℂ)) • ((if a = partner b then (2:ℂ) else 0) • X)
      - (I * (sg a : ℂ)) • ((if partner a = b then (2:ℂ) else 0) • X)
      + ((I * (sg a : ℂ)) * (I * (sg b : ℂ))) • ((if partner a = partner b then (2:ℂ) else 0) • X)) =
      ((1 / 4 : ℂ) * ((if a = b then 2 else 0) - (I * (sg b : ℂ)) * (if a = partner b then 2 else 0)
      - (I * (sg a : ℂ)) * (if partner a = b then 2 else 0)
      + (I * (sg a : ℂ)) * (I * (sg b : ℂ)) * (if partner a = partner b then 2 else 0))) • X := by
    intro X; module
  rw [this, scal_vv, zero_smul]

end QG390L26

open Matrix Complex

namespace QG390L26
open QuarticGauss390.EigenBound

variable {n : ℕ}

lemma star_mulVec_dot (M : Op n) (v w : Vec n) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [star_mulVec, dotProduct_mulVec]

section vac
variable (D : CAR n) (g : Vec n) (hu : ∀ a, uOp D a *ᵥ g = 0) (hg1 : star g ⬝ᵥ g = 1)
include hu

lemma c_g (a : Fin (2 * n)) : D.c a *ᵥ g = vOp D a *ᵥ g := by
  rw [c_eq_uv, add_mulVec, hu, zero_add]

lemma uv_g (a b : Fin (2 * n)) : uOp D a *ᵥ (vOp D b *ᵥ g) = sc a b • g := by
  have e : uOp D a * vOp D b = sc a b • (1 : Op n) - vOp D b * uOp D a :=
    eq_sub_of_add_eq (anti_uv D a b)
  rw [mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hu, mulVec_zero,
    sub_zero]

lemma cc_g (a b : Fin (2 * n)) :
    (D.c a * D.c b) *ᵥ g = sc a b • g + (vOp D a * vOp D b) *ᵥ g := by
  rw [← mulVec_mulVec, c_g D g hu, c_eq_uv D a, add_mulVec, uv_g D g hu, mulVec_mulVec]

lemma u_vv_g (a c d : Fin (2 * n)) :
    uOp D a *ᵥ ((vOp D c * vOp D d) *ᵥ g) = sc a c • (vOp D d *ᵥ g) - sc a d • (vOp D c *ᵥ g) := by
  have e : uOp D a * vOp D c = sc a c • (1 : Op n) - vOp D c * uOp D a :=
    eq_sub_of_add_eq (anti_uv D a c)
  have h0 : uOp D a *ᵥ ((vOp D c * vOp D d) *ᵥ g) = (uOp D a * vOp D c) *ᵥ (vOp D d *ᵥ g) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [h0, e, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, uv_g D g hu, mulVec_smul]

include hg1

lemma inner_vv (a b c d : Fin (2 * n)) :
    star ((vOp D a * vOp D b) *ᵥ g) ⬝ᵥ ((vOp D c * vOp D d) *ᵥ g) =
      sc a c * sc b d - sc a d * sc b c := by
  rw [star_mulVec_dot, conjTranspose_mul, vOp_conjT, vOp_conjT, ← mulVec_mulVec, u_vv_g D g hu,
    mulVec_sub, mulVec_smul, mulVec_smul, uv_g D g hu, uv_g D g hu, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, hg1]
  simp only [smul_eq_mul, mul_one]

omit hg1 in
lemma inner_g_vv (a b : Fin (2 * n)) :
    star g ⬝ᵥ ((vOp D a * vOp D b) *ᵥ g) = 0 := by
  have h : star g ⬝ᵥ ((vOp D a * vOp D b) *ᵥ g) =
      star ((vOp D a * vOp D b)ᴴ *ᵥ g) ⬝ᵥ g := by
    rw [star_mulVec_dot, conjTranspose_conjTranspose]
  rw [h, conjTranspose_mul, vOp_conjT, vOp_conjT, ← mulVec_mulVec, hu, mulVec_zero, star_zero,
    zero_dotProduct]

end vac

noncomputable def Qt (D : CAR n) (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Op n :=
  ∑ a, ∑ b, ((T a b : ℂ) * I) • (D.c a * D.c b)

noncomputable def phi (D : CAR n) (g : Vec n) (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Vec n :=
  ∑ a, ∑ b, ((T a b : ℂ) * I) • ((vOp D a * vOp D b) *ᵥ g)

noncomputable def kap (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : ℂ :=
  ∑ a, ∑ b, (T a b : ℂ) * I * sc a b

section vac2
variable (D : CAR n) (g : Vec n) (hu : ∀ a, uOp D a *ᵥ g = 0)
  (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
include hu

lemma Qt_g : Qt D T *ᵥ g = kap T • g + phi D g T := by
  simp only [Qt, sum_mulVec, smul_mulVec, cc_g D g hu, smul_add, Finset.sum_add_distrib, smul_smul,
    kap, Finset.sum_smul, phi]

lemma g_phi : star g ⬝ᵥ phi D g T = 0 := by
  simp [phi, dotProduct_sum, dotProduct_smul, inner_g_vv D g hu]

omit hu in
lemma phi_eq : phi D g T = ∑ a, ∑ b,
    (((T a b - T b a : ℝ) : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) := by
  have hv : ∀ a b, (vOp D b * vOp D a) *ᵥ g = -((vOp D a * vOp D b) *ᵥ g) := by
    intro a b
    have := anti_vv D a b
    rw [← neg_mulVec, ← eq_neg_of_add_eq_zero_right this]
  have h2 : ∑ a, ∑ b, ((T b a : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) =
      -∑ a, ∑ b, ((T a b : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hv b a, smul_neg]
  have h3 : ∑ a, ∑ b, (((T a b - T b a : ℝ) : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) =
      ∑ a, ∑ b, ((T a b : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) -
      ∑ a, ∑ b, ((T b a : ℂ) * (I / 2)) • ((vOp D a * vOp D b) *ᵥ g) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; rw [← sub_smul]; ring_nf
  rw [h3, h2, sub_neg_eq_add, phi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_smul]; ring_nf

end vac2

lemma dot_sums (α : Fin (2 * n) → Fin (2 * n) → ℂ) (w : Fin (2 * n) → Fin (2 * n) → Vec n) :
    star (∑ a, ∑ b, α a b • w a b) ⬝ᵥ (∑ c, ∑ d, α c d • w c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, star (α a b) * α c d * (star (w a b) ⬝ᵥ w c d) := by
  rw [star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma sumA (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    ∑ c, ∑ d, (K c d : ℂ) * (sc a c * sc b d) =
      ((K a b : ℂ) + I * (sg b : ℂ) * K a (partner b)) +
        I * (sg a : ℂ) * ((K (partner a) b : ℂ) + I * (sg b : ℂ) * K (partner a) (partner b)) := by
  have : ∀ c, ∑ d, (K c d : ℂ) * (sc a c * sc b d) = sc a c * ∑ d, sc b d * (K c d : ℂ) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; ring
  simp only [this, sum_sc]

lemma sumB (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    ∑ c, ∑ d, (K c d : ℂ) * (sc a d * sc b c) =
      ((K b a : ℂ) + I * (sg a : ℂ) * K b (partner a)) +
        I * (sg b : ℂ) * ((K (partner b) a : ℂ) + I * (sg a : ℂ) * K (partner b) (partner a)) := by
  have : ∀ c, ∑ d, (K c d : ℂ) * (sc a d * sc b c) = sc b c * ∑ d, sc a d * (K c d : ℂ) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; ring
  simp only [this, sum_sc]

theorem norm_phi (D : CAR n) (g : Vec n) (hu : ∀ a, uOp D a *ᵥ g = 0) (hg1 : star g ⬝ᵥ g = 1)
    (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (star (phi D g T) ⬝ᵥ phi D g T).re = (1 / 2) * ∑ a, ∑ b, (T a b - T b a) *
      ((T a b - T b a) - sg a * sg b * (T (partner a) (partner b) - T (partner b) (partner a))) := by
  set K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun a b => T a b - T b a with hK
  have hKs : ∀ a b, K b a = - K a b := by intro a b; simp [hK]
  rw [phi_eq, dot_sums]
  simp only [inner_vv D g hu hg1]
  have e1 : ∀ a b c d, star ((((T a b - T b a : ℝ) : ℂ)) * (I / 2)) * ((((T c d - T d c : ℝ) : ℂ)) * (I / 2))
      * (sc a c * sc b d - sc a d * sc b c) =
      ((K a b / 4 : ℝ) : ℂ) * ((K c d : ℂ) * (sc a c * sc b d) - (K c d : ℂ) * (sc a d * sc b c)) := by
    intro a b c d
    simp only [hK, star_mul', Complex.star_def, Complex.conj_ofReal, map_div₀, Complex.conj_I,
      map_ofNat]
    push_cast
    linear_combination (-(T a b - T b a) * (T c d - T d c) / 4 *
      (sc a c * sc b d - sc a d * sc b c)) * Complex.I_sq
  simp only [e1, ← Finset.mul_sum, Finset.sum_sub_distrib, sumA, sumB]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hKs b a, hKs (partner b) (partner a)]
  have hI : I * I = -1 := Complex.I_mul_I
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_neg]
  ring

end QG390L26

open Matrix Complex

namespace QG390L26
open QuarticGauss390.EigenBound

variable {n : ℕ}

noncomputable def pperm : Equiv.Perm (Fin (2 * n)) :=
  Function.Involutive.toPerm partner partner_partner

lemma sum_partner {M : Type*} [AddCommMonoid M] (f : Fin (2 * n) → M) :
    ∑ a, f (partner a) = ∑ a, f a :=
  Equiv.sum_comp (pperm (n := n)) f

lemma bound1 (K : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (1 / 2) * ∑ a, ∑ b, K a b * (K a b - sg a * sg b * K (partner a) (partner b)) ≤
      ∑ a, ∑ b, K a b ^ 2 := by
  have h1 : ∑ a, ∑ b, K a b * (K a b - sg a * sg b * K (partner a) (partner b)) ≤
      ∑ a, ∑ b, ((3 / 2) * K a b ^ 2 + (1 / 2) * K (partner a) (partner b) ^ 2) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hs : (sg a * sg b) * (sg a * sg b) = 1 := by
      have := sg_sq a; have := sg_sq b; nlinarith
    nlinarith [sq_nonneg (K a b + sg a * sg b * K (partner a) (partner b))]
  have h2 : ∑ a, ∑ b, K (partner a) (partner b) ^ 2 = ∑ a, ∑ b, K a b ^ 2 := by
    rw [sum_partner (fun a => ∑ b, K a (partner b) ^ 2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact sum_partner (fun b => K a b ^ 2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

lemma kap_re (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (kap T).re = - ∑ a, sg a * T a (partner a) := by
  have : ∀ a, ∑ b, (T a b : ℂ) * I * sc a b =
      I * ((T a a : ℂ) + I * (sg a : ℂ) * (T a (partner a) : ℂ)) := by
    intro a
    rw [← sum_sc a (fun b => (T a b : ℂ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_; ring
  simp only [kap, this, Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

lemma bound2 (T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (∑ a, sg a * T a (partner a)) ^ 2 ≤ (n / 2) * ∑ a, ∑ b, (T a b - T b a) ^ 2 := by
  have hre : ∑ a, sg a * T (partner a) a = - ∑ a, sg a * T a (partner a) := by
    rw [← sum_partner (fun a => sg a * T (partner a) a)]
    simp only [partner_partner, sg_partner, neg_mul, Finset.sum_neg_distrib]
  have hK : ∑ a, sg a * (T a (partner a) - T (partner a) a) = 2 * ∑ a, sg a * T a (partner a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hre]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => sg a)
    (fun a => T a (partner a) - T (partner a) a)
  have hsg : ∑ a : Fin (2 * n), sg a ^ 2 = 2 * n := by
    simp only [sq, sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; push_cast; ring
  have hle : ∑ a, (T a (partner a) - T (partner a) a) ^ 2 ≤ ∑ a, ∑ b, (T a b - T b a) ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b => (T a b - T b a) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ (partner a))
  rw [hK, hsg] at hcs
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ### frame change -/

noncomputable def Xm (x : Pair n → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun k l => if h : k < l then x ⟨(k, l), h⟩ else 0

lemma sum_pair {M : Type*} [AddCommMonoid M] (F : Fin (2 * n) → Fin (2 * n) → M) :
    ∑ p : Pair n, F p.1.1 p.1.2 = ∑ k, ∑ l, if k < l then F k l else 0 := by
  rw [← Finset.sum_product' (f := fun k l => if k < l then F k l else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun q : Fin (2 * n) × Fin (2 * n) => q.1 < q.2) _
    (fun q => by simp) (fun q => F q.1 q.2)).symm

lemma Xm_pair (x : Pair n → ℝ) (p : Pair n) : Xm x p.1.1 p.1.2 = x p := by
  simp [Xm, p.2]

lemma sum_Xm {M : Type*} [AddCommMonoid M] (x : Pair n → ℝ) (G : ℝ → Fin (2 * n) → Fin (2 * n) → M)
    (hG : ∀ k l, G 0 k l = 0) :
    ∑ p : Pair n, G (x p) p.1.1 p.1.2 = ∑ k, ∑ l, G (Xm x k l) k l := by
  have : ∀ p : Pair n, G (x p) p.1.1 p.1.2 = G (Xm x p.1.1 p.1.2) p.1.1 p.1.2 := by
    intro p; rw [Xm_pair]
  simp only [this]
  rw [sum_pair (fun k l => G (Xm x k l) k l)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rfl
  · simp [Xm, h, hG]

lemma orth_TO {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Oᵀ * O = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 hO
  simpa [star_eq_conjTranspose] using this

lemma c_eq_rot (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (k : Fin (2 * n)) :
    C.c k = ∑ a, (O a k : ℂ) • rotMajorana C O a := by
  unfold rotMajorana
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hOO := orth_TO hO
  have : ∀ i, ∑ a, ((O a k : ℂ) * (O a i : ℂ)) • C.c i = (if k = i then (1:ℂ) else 0) • C.c i := by
    intro i
    rw [← Finset.sum_smul]
    congr 1
    have h := congrFun (congrFun hOO k) i
    simp only [mul_apply, transpose_apply, one_apply] at h
    rw [show (∑ j, (O j k : ℂ) * (O j i : ℂ)) = ((∑ j, O j k * O j i : ℝ) : ℂ) by push_cast; rfl, h]
    split_ifs <;> simp
  simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma sum4 {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → M) :
    ∑ k, ∑ l, ∑ a, ∑ b, f k l a b = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b := by
  calc ∑ k, ∑ l, ∑ a, ∑ b, f k l a b = ∑ k, ∑ a, ∑ l, ∑ b, f k l a b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ l, ∑ b, f k l a b := Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ b, ∑ l, f k l a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma quadHam_eq (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (x : Pair n → ℝ) :
    quadHam C x = Qt (rotCAR C O hO) (O * Xm x * Oᵀ) := by
  have h1 : quadHam C x = ∑ k, ∑ l, ((Xm x k l : ℂ) * I) • (C.c k * C.c l) := by
    unfold quadHam qOp
    rw [← sum_Xm x (fun r k l => ((r : ℂ) * I) • (C.c k * C.c l)) (by intro k l; simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul]
  rw [h1]
  unfold Qt
  simp only [rotCAR_c]
  simp only [c_eq_rot C O hO, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum,
    smul_smul]
  rw [sum4]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [← Finset.sum_smul]
  congr 1
  simp only [mul_apply, transpose_apply]
  push_cast
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma frob_eq_trace {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ∑ a, ∑ b, A a b * B a b = (Aᵀ * B).trace := by
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma trace_conj {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A B : Matrix (Fin m) (Fin m) ℝ) :
    ((O * A * Oᵀ)ᵀ * (O * B * Oᵀ)).trace = (Aᵀ * B).trace := by
  have hOO := orth_TO hO
  rw [transpose_mul, transpose_mul, transpose_transpose]
  have : Oᵀᵀ = O := transpose_transpose O
  calc (O * (Aᵀ * Oᵀ) * (O * B * Oᵀ)).trace = (O * (Aᵀ * (Oᵀ * O) * B) * Oᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᵀ * B * (Oᵀ * O)).trace := by
        rw [hOO, Matrix.mul_one, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc,
          hOO, Matrix.one_mul]
    _ = (Aᵀ * B).trace := by rw [hOO, Matrix.mul_one]

lemma sumK_eq (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (x : Pair n → ℝ) :
    ∑ a, ∑ b, ((O * Xm x * Oᵀ) a b - (O * Xm x * Oᵀ) b a) ^ 2 = 2 * ∑ p, x p ^ 2 := by
  set T := O * Xm x * Oᵀ with hT
  have hTt : Tᵀ = O * (Xm x)ᵀ * Oᵀ := by
    rw [hT, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have e1 : ∑ a, ∑ b, (T a b - T b a) ^ 2 =
      2 * ∑ a, ∑ b, T a b * T a b - 2 * ∑ a, ∑ b, T a b * Tᵀ a b := by
    have hsw : ∑ a, ∑ b, T b a * T b a = ∑ a, ∑ b, T a b * T a b := Finset.sum_comm
    have : ∀ a b, (T a b - T b a) ^ 2 = T a b * T a b + T b a * T b a - 2 * (T a b * Tᵀ a b) := by
      intro a b; simp only [transpose_apply]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsw]; ring
  have e2 : ∑ a, ∑ b, T a b * T a b = ∑ p, x p ^ 2 := by
    rw [frob_eq_trace, hT, trace_conj hO, ← frob_eq_trace]
    rw [← sum_Xm x (fun r k l => r * r) (by intro k l; simp)]
    simp [sq]
  have e3 : ∑ a, ∑ b, T a b * Tᵀ a b = 0 := by
    rw [frob_eq_trace]
    have h' : Tᵀ * Tᵀ = (O * Xm x * Oᵀ)ᵀ * (O * (Xm x)ᵀ * Oᵀ) := by rw [← hTt]
    rw [h', trace_conj hO, ← frob_eq_trace]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    simp only [transpose_apply, Xm]
    split_ifs with h1 h2 <;> first | (exfalso; exact lt_asymm h1 h2) | simp
  rw [e1, e2, e3]; ring

end QG390L26

open Matrix Complex

namespace QG390L26
open QuarticGauss390.EigenBound

variable {n : ℕ}

lemma hu_of_vac (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (g : Vec n)
    (hvac : ∀ j, rotAnnihilation C O j *ᵥ g = 0) :
    ∀ a, uOp (rotCAR C O hO) a *ᵥ g = 0 := by
  intro a
  have ha := a.isLt
  set j : Fin n := ⟨a.val / 2, by omega⟩ with hj
  by_cases h : a.val % 2 = 0
  · have he : evenIdx j = a := by ext; simp only [evenIdx, hj]; omega
    have ho : oddIdx j = partner a := by ext; simp only [oddIdx, hj, partner_val, h, if_true]; omega
    have hs : sg a = 1 := by simp [sg, h]
    have : uOp (rotCAR C O hO) a = rotAnnihilation C O j := by
      unfold uOp rotAnnihilation; rw [rotCAR_c, rotCAR_c, he, ho, hs]; push_cast; rw [mul_one]
    rw [this, hvac]
  · have he : evenIdx j = partner a := by
      ext; simp only [evenIdx, hj, partner_val, h, if_false]; omega
    have ho : oddIdx j = a := by ext; simp only [oddIdx, hj]; omega
    have hs : sg a = -1 := by simp [sg, h]
    have : uOp (rotCAR C O hO) a = (-I) • rotAnnihilation C O j := by
      unfold uOp rotAnnihilation; rw [rotCAR_c, rotCAR_c, he, ho, hs]
      ext i k
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
    rw [this, smul_mulVec, hvac, smul_zero]

lemma tr_pure (g : Vec n) (X : Op n) : (pureProj g * X).trace = star g ⬝ᵥ (X *ᵥ g) := by
  simp only [pureProj, trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma c_anti {C : CAR n} {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma qOp_herm (C : CAR n) (p : Pair n) : (qOp C p)ᴴ = qOp C p := by
  unfold qOp
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    c_anti (ne_of_lt p.2).symm]
  simp [Complex.conj_I]

lemma quadHam_herm (C : CAR n) (x : Pair n → ℝ) : (quadHam C x)ᴴ = quadHam C x := by
  unfold quadHam
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, qOp_herm]; simp

lemma E_conj (g : Vec n) (A : Op n) :
    star g ⬝ᵥ (Aᴴ *ᵥ g) = star (star g ⬝ᵥ (A *ᵥ g)) := by
  rw [← star_mulVec_dot, star_dotProduct]

lemma E_re_of_herm (g : Vec n) (A : Op n) (hA : Aᴴ = A) : (star g ⬝ᵥ (A *ᵥ g)).im = 0 := by
  have h := E_conj g A
  rw [hA] at h
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

lemma dot_self_re_nonneg (v : Vec n) : 0 ≤ (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

lemma E_quad_re (C : CAR n) (g : Vec n) (x : Pair n → ℝ) :
    (star g ⬝ᵥ (quadHam C x *ᵥ g)).re = ∑ p, x p * quadMoments C (pureProj g) p := by
  simp only [quadHam, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum,
    quadMoments, tr_pure, smul_eq_mul, Complex.re_ofReal_mul]

lemma E_quad2_re (C : CAR n) (g : Vec n) (x : Pair n → ℝ) :
    (star g ⬝ᵥ ((quadHam C x * quadHam C x) *ᵥ g)).re =
      ∑ p, ∑ r, x p * x r * momentMatrix C (pureProj g) p r := by
  simp only [quadHam, Finset.sum_mul_sum, smul_mul_smul_comm, sum_mulVec, smul_mulVec,
    dotProduct_sum, dotProduct_smul, Complex.re_sum, momentMatrix, of_apply, Matrix.mul_assoc,
    tr_pure, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]

lemma var_eq (C : CAR n) (g : Vec n) (hg1 : star g ⬝ᵥ g = 1) (x : Pair n → ℝ) :
    variance (pureProj g) (quadHam C x) =
      ∑ p, ∑ r, x p * x r * momentMatrix C (pureProj g) p r -
        (∑ p, x p * quadMoments C (pureProj g) p) ^ 2 := by
  unfold variance expect
  rw [tr_pure, tr_pure]
  set Q := quadHam C x
  set e := star g ⬝ᵥ (Q *ᵥ g) with he
  have h : star g ⬝ᵥ (((Q - e • 1) * (Q - e • 1)) *ᵥ g) = star g ⬝ᵥ ((Q * Q) *ᵥ g) - e * e := by
    simp only [sub_mul, mul_sub, sub_mulVec, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
      Matrix.mul_one, smul_mulVec, one_mulVec, smul_smul, dotProduct_sub, dotProduct_smul, hg1,
      smul_eq_mul, ← he, mul_one]
    ring
  rw [h, Complex.sub_re, E_quad2_re, Complex.mul_re, E_re_of_herm g Q (quadHam_herm C x), he,
    E_quad_re]
  ring

lemma xVx (μ : Pair n → ℝ) (M : Matrix (Pair n) (Pair n) ℝ) (x : Pair n → ℝ) :
    x ⬝ᵥ ((M - vecMulVec μ μ) *ᵥ x) = ∑ p, ∑ r, x p * x r * M p r - (∑ p, x p * μ p) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simp only [dotProduct, mulVec, Matrix.sub_apply, vecMulVec_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- core Gaussian facts -/
theorem gauss_core (C : CAR n) (g : Vec n) (hg : IsGaussian C g) (x : Pair n → ℝ) :
    0 ≤ variance (pureProj g) (quadHam C x) ∧
    variance (pureProj g) (quadHam C x) ≤ 2 * ∑ p, x p ^ 2 ∧
    (∑ p, x p * quadMoments C (pureProj g) p) ^ 2 ≤ n * ∑ p, x p ^ 2 := by
  obtain ⟨hg1, O, hO, hvac⟩ := hg
  have hu := hu_of_vac C O hO g hvac
  set D := rotCAR C O hO
  set T := O * Xm x * Oᵀ
  have hQ : quadHam C x = Qt D T := quadHam_eq C O hO x
  have hE : star g ⬝ᵥ (quadHam C x *ᵥ g) = kap T := by
    rw [hQ, Qt_g D g hu, dotProduct_add, dotProduct_smul, hg1, g_phi D g hu]; simp
  have hvar : variance (pureProj g) (quadHam C x) = (star (phi D g T) ⬝ᵥ phi D g T).re := by
    unfold variance expect
    rw [tr_pure, tr_pure, hE, ← mulVec_mulVec]
    have h1 : (quadHam C x - kap T • (1 : Op n)) *ᵥ g = phi D g T := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hQ, Qt_g D g hu]; abel
    rw [h1, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, g_phi D g hu,
      smul_zero, sub_zero]
    have h2 : star g ⬝ᵥ (quadHam C x *ᵥ phi D g T) = star (quadHam C x *ᵥ g) ⬝ᵥ phi D g T := by
      rw [star_mulVec_dot, quadHam_herm]
    rw [h2, hQ, Qt_g D g hu, star_add, add_dotProduct, star_smul, smul_dotProduct, g_phi D g hu,
      smul_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar]; exact dot_self_re_nonneg _
  · rw [hvar, norm_phi D g hu hg1 T]
    have := bound1 (fun a b => T a b - T b a)
    rw [sumK_eq O hO x] at this
    exact this
  · rw [← E_quad_re, hE, kap_re, neg_sq]
    have := bound2 T
    rw [sumK_eq O hO x] at this
    linarith

end QG390L26

open Matrix Complex

namespace QG390L26
open QuarticGauss390.EigenBound

variable {n : ℕ}

lemma M_symm (C : CAR n) (g : Vec n) (p r : Pair n) :
    momentMatrix C (pureProj g) r p = momentMatrix C (pureProj g) p r := by
  simp only [momentMatrix, of_apply, Matrix.mul_assoc, tr_pure]
  have : (qOp C p * qOp C r)ᴴ = qOp C r * qOp C p := by
    rw [conjTranspose_mul, qOp_herm, qOp_herm]
  rw [← this, E_conj]
  simp

theorem lemma_2_6_core {n : ℕ} (C : CAR n) (g : Vec n) (hg : IsGaussian C g) :
    let μ := quadMoments C (pureProj g)
    let V := momentMatrix C (pureProj g) - vecMulVec μ μ
    V.PosSemidef ∧
    ((2 : ℝ) • (1 : Matrix (Pair n) (Pair n) ℝ) - V).PosSemidef ∧
    (∀ x : Pair n → ℝ,
      variance (pureProj g) (quadHam C x) = x ⬝ᵥ (V *ᵥ x) ∧
      x ⬝ᵥ (V *ᵥ x) ≤ 2 * ∑ p, x p ^ 2) := by
  intro μ V
  have hg1 : star g ⬝ᵥ g = 1 := hg.1
  have hvar : ∀ x, variance (pureProj g) (quadHam C x) = x ⬝ᵥ (V *ᵥ x) := by
    intro x; rw [var_eq C g hg1 x, xVx]
  have hVij : ∀ i j, V j i = V i j := by
    intro i j
    simp only [V, μ, Matrix.sub_apply, vecMulVec_apply, M_symm C g i j]
    ring
  have hsymm : V.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial, hVij]
  refine ⟨?_, ?_, fun x => ⟨hvar x, ?_⟩⟩
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x => ?_⟩
    rw [star_trivial, ← hvar]; exact (gauss_core C g hg x).1
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
    · rw [star_trivial]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, hVij, eq_comm (a := j)]
    · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        ← hvar]
      have h1 := (gauss_core C g hg x).2.1
      have h2 : x ⬝ᵥ x = ∑ p, x p ^ 2 := by simp [dotProduct, sq]
      rw [h2, smul_eq_mul]; linarith
  · rw [← hvar]; exact (gauss_core C g hg x).2.1

theorem mu_core {n : ℕ} (C : CAR n) (g : Vec n) (hg : IsGaussian C g) :
    ∑ p : Pair n, quadMoments C (pureProj g) p ^ 2 ≤ n := by
  have h := (gauss_core C g hg (quadMoments C (pureProj g))).2.2
  have hS : ∑ p, quadMoments C (pureProj g) p * quadMoments C (pureProj g) p =
      ∑ p : Pair n, quadMoments C (pureProj g) p ^ 2 := by simp [sq]
  rw [hS] at h
  have h0 : 0 ≤ ∑ p : Pair n, quadMoments C (pureProj g) p ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end QG390L26

open QuarticGauss390.EigenBound QG390L26 Matrix in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (g : Vec n) (hg : IsGaussian C g) :
    let μ := quadMoments C (pureProj g)
    let V := momentMatrix C (pureProj g) - vecMulVec μ μ
    V.PosSemidef ∧
    ((2 : ℝ) • (1 : Matrix (Pair n) (Pair n) ℝ) - V).PosSemidef ∧
    (∀ x : Pair n → ℝ,
      variance (pureProj g) (quadHam C x) = x ⬝ᵥ (V *ᵥ x) ∧
      x ⬝ᵥ (V *ᵥ x) ≤ 2 * ∑ p, x p ^ 2) :=
  lemma_2_6_core C g hg
