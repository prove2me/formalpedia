-- Prove2me | solution 1 for VSPSqrt.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:08:05.041195+00:00
-- url     : https://prove2.me/submissions/8f148519-4f77-401c-bb0c-f60d02a7588d

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_5e.hex_73.Thm_VSPSqrt_lemma_4_2
import Theorems.hex_c2.hex_13.Thm_VSPSqrt_lemma_4_3
import Theorems.hex_ca.hex_b8.Thm_VSPSqrt_lemma_2_1
import Theorems.hex_1a.hex_7e.Thm_VSPSqrt_lemma_2_2
import Theorems.hex_c3.hex_3f.Thm_VSPSqrt_lemma_4_1
import Theorems.hex_ce.hex_cf.Thm_VSPSqrt_theorem_5_2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt.FluctAux
open VSPSqrt

variable {n : ℕ}

/-- real-matrix bilinear form on complex vectors -/
noncomputable def bR (X : Mat n) (u w : Fin n → ℂ) : ℂ := ∑ i, ∑ j, u i * (X i j : ℂ) * w j

lemma bilin_cMat (G X : Mat n) (u w : Fin n → ℂ) :
    bilin (cMat G X) u w = bR G u w + I * bR X u w := by
  simp only [bilin, cMat, bR, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bR_add_left (X : Mat n) (u v w : Fin n → ℂ) : bR X (u + v) w = bR X u w + bR X v w := by
  simp only [bR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bR_add_right (X : Mat n) (u v w : Fin n → ℂ) : bR X w (u + v) = bR X w u + bR X w v := by
  simp only [bR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bR_zero_left (X : Mat n) (w : Fin n → ℂ) : bR X 0 w = 0 := by simp [bR]
lemma bR_zero_right (X : Mat n) (w : Fin n → ℂ) : bR X w 0 = 0 := by simp [bR]

lemma bR_add_mat (X Y : Mat n) (u w : Fin n → ℂ) : bR (X + Y) u w = bR X u w + bR Y u w := by
  simp only [bR, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

lemma bR_sub_mat (X Y : Mat n) (u w : Fin n → ℂ) : bR (X - Y) u w = bR X u w - bR Y u w := by
  simp only [bR, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

lemma bR_symm (X : Mat n) (hX : X.IsSymm) (u w : Fin n → ℂ) : bR X u w = bR X w u := by
  unfold bR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hX.apply j i]; ring

/-- apply a real matrix to a complex vector -/
noncomputable def mv (P : Mat n) (u : Fin n → ℂ) : Fin n → ℂ := fun k => ∑ i, (P k i : ℂ) * u i

lemma sum4_comm (F : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ i, ∑ j, ∑ c, ∑ d, F i j c d = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := by
  calc ∑ i, ∑ j, ∑ c, ∑ d, F i j c d = ∑ i, ∑ c, ∑ j, ∑ d, F i j c d :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j, ∑ d, F i j c d := Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ d, ∑ j, F i j c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma bR_conj (P X : Mat n) (hP : P.IsSymm) (u w : Fin n → ℂ) :
    bR (P * X * P) u w = bR X (mv P u) (mv P w) := by
  have h1 : bR (P * X * P) u w =
      ∑ i, ∑ j, ∑ c, ∑ d, u i * (P i c : ℂ) * (X c d : ℂ) * (P d j : ℂ) * w j := by
    simp only [bR, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have h2 : bR X (mv P u) (mv P w) =
      ∑ c, ∑ d, ∑ i, ∑ j, u i * (P i c : ℂ) * (X c d : ℂ) * (P d j : ℂ) * w j := by
    simp only [bR, mv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hP.apply i c]; ring
  rw [h1, h2, sum4_comm]

lemma projMat_symm (E : Submodule ℝ (Vec n)) : (projMat E).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, projMat]
  have h1 := E.inner_starProjection_left_eq_right (EuclideanSpace.single j (1:ℝ)) (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h1.symm

lemma sum_projMat (E : Submodule ℝ (Vec n)) (r : Vec n) (k : Fin n) :
    ∑ i, projMat E k i * r i = E.starProjection r k := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr r]
  simp [projMat, map_sum, map_smul, mul_comm]

lemma projMat_mul_self (E : Submodule ℝ (Vec n)) : projMat E * projMat E = projMat E := by
  ext i j
  rw [Matrix.mul_apply]
  have h : ∀ k, projMat E k j = E.starProjection (EuclideanSpace.single j 1) k := fun k => rfl
  simp_rw [h]
  rw [sum_projMat, Submodule.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem _)]

lemma mv_add (P : Mat n) (u v : Fin n → ℂ) : mv P (u + v) = mv P u + mv P v := by
  funext k; simp [mv, mul_add, Finset.sum_add_distrib]

lemma mv_projMat_cplx (E : Submodule ℝ (Vec n)) (r s : Vec n) :
    mv (projMat E) (cplx r s) = cplx (E.starProjection r) (E.starProjection s) := by
  funext k
  simp only [mv, cplx, ← sum_projMat E r k, ← sum_projMat E s k]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma cplx_add (a b c d : Vec n) : cplx (a + b) (c + d) = cplx a c + cplx b d := by
  funext i; simp [cplx]; ring

lemma cplx_zero : cplx (0 : Vec n) 0 = 0 := by funext i; simp [cplx]

/-- The coupled matrix: EE block from `G'`, the rest from `G''`. -/
noncomputable def Amat (E : Submodule ℝ (Vec n)) (G' G'' : Mat n) : Mat n :=
  projMat E * G' * projMat E + (G'' - projMat E * G'' * projMat E)

lemma key_identity (E : Submodule ℝ (Vec n)) (y Yw Z Z' : Vec n) (G G' G'' : Mat n)
    (hy : y ∈ E) (hYw : Yw ∈ Eᗮ) (hG : G.IsSymm) (hG'' : G''.IsSymm) :
    bilin (cMat G (Amat E G' G'')) (cplx (y + Yw) (E.starProjection Z + Eᗮ.starProjection Z'))
        (cplx (y + Yw) (E.starProjection Z + Eᗮ.starProjection Z')) / 2 - (center E y G : ℂ) =
      flatFluct E y Z G G' + bulkV Eᗮ (cplx y (E.starProjection Z)) Yw Z' G G'' := by
  set a := cplx y (E.starProjection Z) with ha
  set b := cplx Yw (Eᗮ.starProjection Z') with hb
  have hsplit : cplx (y + Yw) (E.starProjection Z + Eᗮ.starProjection Z') = a + b := cplx_add _ _ _ _
  have hPa : mv (projMat E) a = a := by
    rw [ha, mv_projMat_cplx, Submodule.starProjection_eq_self_iff.mpr hy,
      Submodule.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem _)]
  have hPb : mv (projMat E) b = 0 := by
    rw [hb, mv_projMat_cplx, (Submodule.starProjection_apply_eq_zero_iff E).mpr hYw,
      (Submodule.starProjection_apply_eq_zero_iff E).mpr (Eᗮ.starProjection_apply_mem _), cplx_zero]
  have hPab : mv (projMat E) (a + b) = a := by rw [mv_add, hPa, hPb, add_zero]
  have hPs := projMat_symm E
  rw [hsplit]
  simp only [flatFluct, flatQ, bulkV, ← ha, ← hb, bilin_cMat, Amat, bR_add_mat, bR_sub_mat,
    bR_conj _ _ hPs, hPab]
  simp only [bR_add_left, bR_add_right]
  rw [bR_symm G hG b a, bR_symm G'' hG'' b a]
  ring


/-! ## Gaussian measures -/


instance instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

instance instSecondCountableMat (n : ℕ) : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instGaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma measurable_symOfRaw (n : ℕ) : Measurable (symOfRaw n) := by
  unfold symOfRaw
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  split_ifs <;> fun_prop

instance instProbGoe (n : ℕ) : IsProbabilityMeasure (goe n) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw n).aemeasurable

lemma gauss_split (E : Submodule ℝ (Vec n)) :
    MeasurePreserving (fun p : Vec n × Vec n => E.starProjection p.1 + Eᗮ.starProjection p.2)
      ((gaussVec n).prod (gaussVec n)) (gaussVec n) := by
  have hm : Measurable (fun p : Vec n × Vec n => E.starProjection p.1 + Eᗮ.starProjection p.2) := by
    fun_prop
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [inner_add_left, Submodule.inner_starProjection_left_eq_right, ofReal_add, add_mul,
    Complex.exp_add]
  rw [integral_prod_mul (fun x : Vec n => cexp ((inner ℝ x (E.starProjection t) : ℝ) * I))
    (fun x : Vec n => cexp ((inner ℝ x (Eᗮ.starProjection t) : ℝ) * I))]
  simp only [← charFun_apply, gaussVec, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have := E.norm_sq_eq_add_norm_sq_starProjection t
  have h2 : ((‖t‖ : ℂ)) ^ 2 = (‖E.starProjection t‖ : ℂ) ^ 2 + (‖Eᗮ.starProjection t‖ : ℂ) ^ 2 := by
    exact_mod_cast this
  rw [h2]; ring


/-! ## GOE -/


/-- Frobenius pairing. -/
def fr (X Y : Mat n) : ℝ := ∑ a, ∑ b, X a b * Y a b

lemma sum_tri (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, f a b =
      ∑ a, ∑ b, (if a < b then f a b + f b a else if a = b then f a b else 0) := by
  have h1 : ∀ a b, f a b = (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ a, ∑ b, (if b < a then f a b else 0) = ∑ a, ∑ b, (if a < b then f b a else 0) :=
    Finset.sum_comm
  have h3 : ∀ a b, (if a < b then f a b + f b a else if a = b then f a b else 0) =
      (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if a < b then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
  simp_rw [h3]
  calc ∑ a, ∑ b, f a b = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = _ := by simp only [Finset.sum_add_distrib, h2]

/-- coefficients of the GOE pairing in the raw Gaussians -/
noncomputable def cc (T : Mat n) (a b : Fin n) : ℝ :=
  if a < b then T a b + T b a else if a = b then Real.sqrt 2 * T a b else 0

lemma fr_symOfRaw (T : Mat n) (g : Fin n → Fin n → ℝ) :
    fr (symOfRaw n g) T = ∑ a, ∑ b, cc T a b * g a b := by
  unfold fr
  rw [sum_tri]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [cc, symOfRaw, h, h.ne, h.ne', not_lt.2 h.le]; ring
  · subst h; simp [cc, symOfRaw]; ring
  · simp [cc, h.ne', not_lt.2 h.le]

lemma sum_cc_sq (T : Mat n) :
    ∑ a, ∑ b, cc T a b ^ 2 = fr (T + T.transpose) (T + T.transpose) / 2 := by
  unfold fr
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [sum_tri (fun a b => (T + T.transpose) a b * (T + T.transpose) a b / 2)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [cc, h]; ring
  · subst h; simp [cc]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [cc, h.ne', not_lt.2 h.le]

lemma charFun_gauss01 (c : ℝ) : ∫ x, cexp ((c * x : ℝ) * I) ∂(gaussianReal 0 1) = cexp (-(c ^ 2 : ℝ) / 2) := by
  have := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at this
  push_cast at this ⊢
  rw [this]; congr 1; ring

lemma measurable_frexp (T : Mat n) : Measurable (fun M : Mat n => cexp ((fr M T : ℂ) * I)) := by
  apply Continuous.measurable; unfold fr; fun_prop

lemma goe_char (T : Mat n) :
    ∫ M, cexp ((fr M T : ℂ) * I) ∂(goe n) =
      cexp (-(fr (T + T.transpose) (T + T.transpose) : ℂ) / 4) := by
  unfold goe
  rw [integral_map (measurable_symOfRaw n).aemeasurable (measurable_frexp T).aestronglyMeasurable]
  simp_rw [fr_symOfRaw, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun a (ga : Fin n → ℝ) => ∏ b, cexp ((cc T a b * ga b : ℝ) * I))]
  have hin : ∀ a, ∫ ga : Fin n → ℝ, ∏ b, cexp ((cc T a b * ga b : ℝ) * I)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = ∏ b, cexp (-(cc T a b ^ 2 : ℝ) / 2) := by
    intro a
    rw [integral_fintype_prod_eq_prod (fun b (x : ℝ) => cexp ((cc T a b * x : ℝ) * I))]
    simp_rw [charFun_gauss01]
  simp_rw [hin, ← Complex.exp_sum]
  congr 1
  have hfr : (fr (T + T.transpose) (T + T.transpose) : ℂ) = 2 * ∑ a, ∑ b, ((cc T a b : ℂ)) ^ 2 := by
    have := sum_cc_sq T
    have h' : fr (T + T.transpose) (T + T.transpose) = 2 * ∑ a, ∑ b, cc T a b ^ 2 := by
      rw [this]; ring
    rw [h']; push_cast; ring
  rw [hfr, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

noncomputable def flat (M : Mat n) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

def unflat (t : EuclideanSpace ℝ (Fin n × Fin n)) : Mat n := fun a b => t (a, b)

lemma inner_flat (M : Mat n) (t : EuclideanSpace ℝ (Fin n × Fin n)) :
    inner ℝ (flat M) t = fr M (unflat t) := by
  simp [flat, unflat, fr, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

lemma mat_ext (μ ν : Measure (Mat n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ T : Mat n, ∫ M, cexp ((fr M T : ℂ) * I) ∂μ = ∫ M, cexp ((fr M T : ℂ) * I) ∂ν) :
    μ = ν := by
  have hf : Measurable (flat (n := n)) := by unfold flat; fun_prop
  have hu : Measurable (unflat (n := n)) := by unfold unflat; fun_prop
  have key : μ.map flat = ν.map flat := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop),
      integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [inner_flat]
    exact h _
  have hid : unflat ∘ flat = (id : Mat n → Mat n) := funext fun M => rfl
  calc μ = (μ.map flat).map unflat := by rw [Measure.map_map hu hf, hid, Measure.map_id]
    _ = (ν.map flat).map unflat := by rw [key]
    _ = ν := by rw [Measure.map_map hu hf, hid, Measure.map_id]

lemma fr_add_left (X Y T : Mat n) : fr (X + Y) T = fr X T + fr Y T := by
  simp only [fr, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
lemma fr_sub_left (X Y T : Mat n) : fr (X - Y) T = fr X T - fr Y T := by
  simp only [fr, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
lemma fr_sub_right (X Y T : Mat n) : fr T (X - Y) = fr T X - fr T Y := by
  simp only [fr, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma fr_comm (X Y : Mat n) : fr X Y = fr Y X := by
  simp only [fr, mul_comm]

lemma sum4_comm' (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ c, ∑ d, F i j c d = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := by
  calc ∑ i, ∑ j, ∑ c, ∑ d, F i j c d = ∑ i, ∑ c, ∑ j, ∑ d, F i j c d :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j, ∑ d, F i j c d := Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ d, ∑ j, F i j c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma fr_conj (P X T : Mat n) (hP : P.IsSymm) : fr (P * X * P) T = fr X (P * T * P) := by
  have h1 : fr (P * X * P) T = ∑ a, ∑ b, ∑ c, ∑ d, P a c * X c d * P d b * T a b := by
    simp only [fr, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  have h2 : fr X (P * T * P) = ∑ c, ∑ d, ∑ a, ∑ b, P a c * X c d * P d b * T a b := by
    simp only [fr, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP.apply a c, hP.apply d b]; ring
  rw [h1, h2, sum4_comm']

lemma quad_identity (P T : Mat n) (hP : P.IsSymm) (hPP : P * P = P) :
    fr (P * T * P + (P * T * P).transpose) (P * T * P + (P * T * P).transpose) +
      fr ((T - P * T * P) + (T - P * T * P).transpose) ((T - P * T * P) + (T - P * T * P).transpose)
      = fr (T + T.transpose) (T + T.transpose) := by
  have hPt : P.transpose = P := hP
  set U := T + T.transpose
  have hS : P * T * P + (P * T * P).transpose = P * U * P := by
    simp only [U, Matrix.transpose_mul, hPt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hV : (T - P * T * P) + (T - P * T * P).transpose = U - P * U * P := by
    rw [Matrix.transpose_sub, ← hS]; simp only [U]; abel
  rw [hS, hV]
  have hPUP : P * (P * U * P) * P = P * U * P := by
    calc P * (P * U * P) * P = (P * P) * U * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * U * P := by rw [hPP]
  have hUV : fr U (P * U * P) = fr (P * U * P) (P * U * P) := by
    rw [fr_conj _ _ _ hP, hPUP]
  rw [fr_sub_left, fr_sub_right, fr_sub_right, fr_comm (P * U * P) U, hUV]
  ring


lemma goe_split (E : Submodule ℝ (Vec n)) :
    MeasurePreserving (fun p : Mat n × Mat n => Amat E p.1 p.2) ((goe n).prod (goe n)) (goe n) := by
  have hm : Measurable (fun p : Mat n × Mat n => Amat E p.1 p.2) := by
    apply Continuous.measurable; unfold Amat; fun_prop
  refine ⟨hm, mat_ext _ _ fun T => ?_⟩
  rw [integral_map hm.aemeasurable (measurable_frexp T).aestronglyMeasurable]
  have hPs := projMat_symm E
  set P := projMat E with hP
  set S := P * T * P with hSdef
  have hfr : ∀ G' G'' : Mat n, fr (Amat E G' G'') T = fr G' S + fr G'' (T - S) := by
    intro G' G''
    simp only [Amat, fr_add_left, fr_sub_left, fr_conj _ _ _ hPs, fr_sub_right, ← hP]
    ring
  simp_rw [hfr, ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun G' : Mat n => cexp ((fr G' S : ℂ) * I))
    (fun G'' : Mat n => cexp ((fr G'' (T - S) : ℂ) * I)), goe_char, goe_char, goe_char,
    ← Complex.exp_add]
  congr 1
  have := quad_identity P T hPs (projMat_mul_self E)
  rw [← this]; push_cast; ring

/-! ## Bulk law, rearrangement and the coupling map -/

lemma bulk_prob (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) : IsProbabilityMeasure (bulkLawOn Eᗮ φ) := by
  constructor
  unfold bulkLawOn
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable φ (subGauss Eᗮ) :=
    Integrable.of_integral_ne_zero (by rw [hφ.2.2.1]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hφ.2.1), hφ.2.2.1,
    ENNReal.ofReal_one]

lemma rearr4 {α β δ ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    [MeasurableSpace ε] (μa : Measure α) (μb : Measure β) (μd : Measure δ) (μe : Measure ε)
    [SFinite μa] [SFinite μb] [SFinite μd] [SFinite μe] :
    MeasurePreserving (fun x : (α × β) × (δ × ε) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μa.prod μb).prod (μd.prod μe)) ((μa.prod μd).prod (μb.prod μe)) := by
  have g1 := measurePreserving_prodAssoc μa μb (μd.prod μe)
  have g2 := (MeasurePreserving.id μa).prod
    ((measurePreserving_prodAssoc μb μd μe).symm MeasurableEquiv.prodAssoc)
  have g3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μd)).prod (MeasurePreserving.id μe))
  have g4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μd μb μe)
  have g5 := (measurePreserving_prodAssoc μa μd (μb.prod μe)).symm MeasurableEquiv.prodAssoc
  have h := g5.comp (g4.comp (g3.comp (g2.comp g1)))
  exact h

lemma rearr5 {α β γ δ ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [MeasurableSpace ε] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) (μe : Measure ε)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] [SFinite μe] :
    MeasurePreserving (fun x : (α × β) × (γ × (δ × ε)) =>
        (x.2.1, ((x.1.1, x.2.2.1), (x.1.2, x.2.2.2))))
      ((μa.prod μb).prod (μc.prod (μd.prod μe))) (μc.prod ((μa.prod μd).prod (μb.prod μe))) := by
  have f1 := Measure.measurePreserving_swap (μ := μa.prod μb) (ν := μc.prod (μd.prod μe))
  have f2 := measurePreserving_prodAssoc μc (μd.prod μe) (μa.prod μb)
  have f3 := (MeasurePreserving.id μc).prod
    (Measure.measurePreserving_swap (μ := μd.prod μe) (ν := μa.prod μb))
  have f4 := (MeasurePreserving.id μc).prod (rearr4 μa μb μd μe)
  have h := f4.comp (f3.comp (f2.comp f1))
  exact h

/-- The coupling map. -/
noncomputable def Phi (E : Submodule ℝ (Vec n)) (y : Vec n)
    (x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n))) : Vec n × (Vec n × Mat n) :=
  (y + x.2.1, (E.starProjection x.1.1 + Eᗮ.starProjection x.2.2.1, Amat E x.1.2 x.2.2.2))

lemma Phi_mp (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) :
    MeasurePreserving (Phi E y)
      (((gaussVec n).prod (goe n)).prod ((bulkLawOn Eᗮ φ).prod ((gaussVec n).prod (goe n))))
      ((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) := by
  have := bulk_prob E φ σ B hφ
  have hR := rearr5 (gaussVec n) (goe n) (bulkLawOn Eᗮ φ) (gaussVec n) (goe n)
  have hY : MeasurePreserving (fun z : Vec n => y + z) (bulkLawOn Eᗮ φ) (componentLaw E y φ) :=
    ⟨measurable_const_add y, rfl⟩
  have hPsi := hY.prod ((gauss_split E).prod (goe_split E))
  exact hPsi.comp hR

/-! ## Almost-sure properties -/

lemma symOfRaw_symm (g : Fin n → Fin n → ℝ) : (symOfRaw n g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symOfRaw]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.ne', not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne, h.ne', not_lt.2 h.le]

lemma ae_goe_symm : ∀ᵐ M ∂(goe n), M.IsSymm := by
  have hmeas : MeasurableSet {M : Mat n | M.IsSymm} := by
    have h1 : Measurable (fun M : Mat n => M.transpose) := by
      apply Continuous.measurable; fun_prop
    exact measurableSet_eq_fun h1 measurable_id
  unfold goe
  rw [ae_map_iff (measurable_symOfRaw n).aemeasurable hmeas]
  exact ae_of_all _ symOfRaw_symm

lemma ae_bulk_mem (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) :
    ∀ᵐ x ∂(bulkLawOn Eᗮ φ), x ∈ Eᗮ := by
  have hmeas : MeasurableSet {x : Vec n | x ∈ Eᗮ} :=
    (Submodule.isClosed_orthogonal E).measurableSet
  have h1 : ∀ᵐ x ∂(subGauss Eᗮ), x ∈ Eᗮ := by
    unfold subGauss
    rw [ae_map_iff (by fun_prop) hmeas]
    exact ae_of_all _ fun Z => Eᗮ.starProjection_apply_mem Z
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

/-! ## All moments -/

section AM
variable {α : Type*} [MeasurableSpace α]

/-- `f` has finite moments of every order. -/
def AM (μ : Measure α) (f : α → ℂ) : Prop := ∀ k : ℕ, MemLp f k μ
/-- real version -/
def AMr (μ : Measure α) (f : α → ℝ) : Prop := ∀ k : ℕ, MemLp f k μ

lemma holder2 (k : ℕ) : ENNReal.HolderTriple ((2 * k : ℕ) : ENNReal) ((2 * k : ℕ) : ENNReal) k := by
  constructor
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

variable {μ : Measure α}

lemma am_mul {f g : α → ℂ} (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x * g x) := by
  intro k
  have := holder2 k
  exact MemLp.mul' (hg (2 * k)) (hf (2 * k))

lemma am_add {f g : α → ℂ} (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x + g x) :=
  fun k => (hf k).add (hg k)

lemma am_sub {f g : α → ℂ} (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x - g x) :=
  fun k => (hf k).sub (hg k)

lemma am_const [IsFiniteMeasure μ] (c : ℂ) : AM μ (fun _ => c) := fun k => memLp_const c

lemma am_sum {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i, AM μ (f i)) :
    AM μ (fun x => ∑ i ∈ s, f i x) := fun k => memLp_finsetSum s fun i _ => hf i k

lemma am_pow [IsFiniteMeasure μ] {f : α → ℂ} (hf : AM μ f) (m : ℕ) : AM μ (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using am_const (μ := μ) 1
  | succ m ih => simpa [pow_succ] using am_mul ih hf

lemma am_ofReal {f : α → ℝ} (hf : AMr μ f) : AM μ (fun x => (f x : ℂ)) := fun k => (hf k).ofReal

lemma amr_comp {β : Type*} [MeasurableSpace β] {ν : Measure β} {g : α → β} {f : β → ℝ}
    (hg : MeasurePreserving g μ ν) (hf : AMr ν f) : AMr μ (fun x => f (g x)) :=
  fun k => (hf k).comp_measurePreserving hg

lemma am_cplx [IsFiniteMeasure μ] {a b : α → Vec n} (ha : ∀ i, AMr μ (fun x => a x i))
    (hb : ∀ i, AMr μ (fun x => b x i)) (i : Fin n) :
    AM μ (fun x => cplx (a x) (b x) i) := by
  simp only [cplx]
  exact am_add (am_ofReal (ha i)) (am_mul (am_const I) (am_ofReal (hb i)))

lemma am_bilin [IsFiniteMeasure μ] (G : Mat n) {g : α → Mat n} {u w : α → Fin n → ℂ}
    (hg : ∀ a b, AMr μ (fun x => g x a b)) (hu : ∀ i, AM μ (fun x => u x i))
    (hw : ∀ i, AM μ (fun x => w x i)) :
    AM μ (fun x => bilin (cMat G (g x)) (u x) (w x)) := by
  simp only [bilin, cMat]
  refine am_sum _ fun i => am_sum _ fun j => ?_
  exact am_mul (am_mul (hu i) (am_add (am_const _) (am_mul (am_const I) (am_ofReal (hg i j)))))
    (hw j)

end AM

lemma amr_gauss_proj (K : Submodule ℝ (Vec n)) (i : Fin n) :
    AMr (gaussVec n) (fun Z => K.starProjection Z i) := by
  intro k
  have := IsGaussian.memLp_dual (gaussVec n) ((EuclideanSpace.proj i).comp K.starProjection) k
    (ENNReal.natCast_ne_top k)
  exact this

lemma amr_bulk (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) (i : Fin n) :
    AMr (bulkLawOn Eᗮ φ) (fun x => x i) := by
  intro k
  have hle : bulkLawOn Eᗮ φ ≤ ENNReal.ofReal (Real.exp σ) • subGauss Eᗮ := by
    unfold bulkLawOn
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hφ.2.2.2.1] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  refine MemLp.of_measure_le_smul ENNReal.ofReal_ne_top hle ?_
  unfold subGauss
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact amr_gauss_proj Eᗮ i k

lemma amr_goe (a b : Fin n) : AMr (goe n) (fun M => M a b) := by
  intro k
  unfold goe
  rw [memLp_map_measure_iff (by fun_prop : Measurable fun M : Mat n => M a b).aestronglyMeasurable
    (measurable_symOfRaw n).aemeasurable]
  have coord : ∀ i j, MemLp (fun g : Fin n → Fin n → ℝ => g i j) k
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro i j
    have h1 := measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) i
    have h2 := measurePreserving_eval (fun _ : Fin n => gaussianReal (0 : ℝ) 1) j
    exact (memLp_id_gaussianReal' (μ := 0) (v := 1) k (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (h2.comp h1)
  show MemLp (fun g => symOfRaw n g a b) k _
  unfold symOfRaw
  split_ifs with h1 h2
  · exact (coord a a).const_mul _
  · exact coord a b
  · exact coord b a

lemma amr_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (c : ℝ) :
    AMr μ (fun _ => c) := fun k => memLp_const c

lemma measurable_F (E : Submodule ℝ (Vec n)) (y : Vec n) (G : Mat n) (l : ℕ) :
    Measurable (fun q : Vec n × (Vec n × Mat n) =>
      (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 - (center E y G : ℂ)) ^ l) := by
  unfold bilin cMat cplx
  fun_prop

theorem fluctuation_identity (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (hy : y ∈ E)
    (φ : Vec n → ℝ) (σ B : ℝ) (hφ : IsSGDensityOn Eᗮ φ σ B) (G : Mat n) (hG : G.IsSymm)
    (l : ℕ) :
    ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 - (center E y G : ℂ)) ^ l
        ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
        ∫ q, flatFluct E y q.1 G q.2 ^ (l - j) *
            tiltedMoment E φ j y (E.starProjection q.1) G
          ∂((gaussVec n).prod (goe n)) := by
  have := bulk_prob E φ σ B hφ
  set μR := ((gaussVec n).prod (goe n)).prod ((bulkLawOn Eᗮ φ).prod ((gaussVec n).prod (goe n)))
    with hμR
  have hPhi := Phi_mp E y φ σ B hφ
  set eps : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) → ℂ :=
    fun x => flatFluct E y x.1.1 G x.1.2 with heps
  set V : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) → ℂ :=
    fun x => bulkV Eᗮ (cplx y (E.starProjection x.1.1)) x.2.1 x.2.2.1 G x.2.2.2 with hV
  -- step 1: transport along the coupling
  have h1 : ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
      (center E y G : ℂ)) ^ l ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) =
      ∫ x, (eps x + V x) ^ l ∂μR := by
    rw [← hPhi.map_eq, integral_map hPhi.measurable.aemeasurable
      (measurable_F E y G l).aestronglyMeasurable]
    apply integral_congr_ae
    have hmp1 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.2.1)
        μR (bulkLawOn Eᗮ φ) := measurePreserving_fst.comp measurePreserving_snd
    have hmp2 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.2.2.2)
        μR (goe n) := measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
    filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_bulk_mem E φ),
      hmp2.quasiMeasurePreserving.ae ae_goe_symm] with x hx1 hx2
    simp only [Phi]
    rw [key_identity E y x.2.1 x.1.1 x.2.2.1 G x.1.2 x.2.2.2 hy hx1 hG hx2]
  rw [h1]
  -- moments
  have hfst1 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.1.1)
      μR (gaussVec n) := measurePreserving_fst.comp measurePreserving_fst
  have hfst2 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.1.2)
      μR (goe n) := measurePreserving_snd.comp measurePreserving_fst
  have hsnd1 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.2.1)
      μR (bulkLawOn Eᗮ φ) := measurePreserving_fst.comp measurePreserving_snd
  have hsnd2 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.2.2.1)
      μR (gaussVec n) := measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hsnd3 : MeasurePreserving (fun x : (Vec n × Mat n) × (Vec n × (Vec n × Mat n)) => x.2.2.2)
      μR (goe n) := measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hZ1 : ∀ i, AMr μR (fun x => E.starProjection x.1.1 i) := fun i =>
    amr_comp hfst1 (amr_gauss_proj E i)
  have hG1 : ∀ a b, AMr μR (fun x => x.1.2 a b) := fun a b => amr_comp hfst2 (amr_goe a b)
  have hY : ∀ i, AMr μR (fun x => x.2.1 i) := fun i => amr_comp hsnd1 (amr_bulk E φ σ B hφ i)
  have hZ2 : ∀ i, AMr μR (fun x => Eᗮ.starProjection x.2.2.1 i) := fun i =>
    amr_comp hsnd2 (amr_gauss_proj Eᗮ i)
  have hG2 : ∀ a b, AMr μR (fun x => x.2.2.2 a b) := fun a b => amr_comp hsnd3 (amr_goe a b)
  have hu : ∀ i, AM μR (fun x => cplx y (E.starProjection x.1.1) i) :=
    am_cplx (a := fun _ => y) (fun i => amr_const _) hZ1
  have hw : ∀ i, AM μR (fun x => cplx x.2.1 (Eᗮ.starProjection x.2.2.1) i) :=
    am_cplx hY hZ2
  have hεm : AM μR eps := by
    simp only [heps, flatFluct, flatQ, div_eq_mul_inv]
    exact am_sub (am_mul (am_bilin G hG1 hu hu) (am_const _)) (am_const _)
  have hVm : AM μR V := by
    simp only [hV, bulkV, div_eq_mul_inv]
    exact am_add (am_mul (am_bilin G hG2 hw hw) (am_const _)) (am_bilin G hG2 hu hw)
  have hint : ∀ j, Integrable (fun x => eps x ^ (l - j) * V x ^ j) μR := by
    intro j
    have := am_mul (am_pow hεm (l - j)) (am_pow hVm j) 1
    rw [Nat.cast_one, memLp_one_iff_integrable] at this
    exact this
  -- binomial expansion
  have h2 : ∀ x, (eps x + V x) ^ l =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) * (eps x ^ (l - j) * V x ^ j) := by
    intro x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h2]
  rw [integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_prod _ (hint j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [heps, hV]
  rw [integral_const_mul]
  rfl

end VSPSqrt.FluctAux

open scoped ENNReal

namespace VSPSqrt.CompBoundAux
open VSPSqrt

section Generic
variable {α : Type*} [MeasurableSpace α]

lemma eLpNorm_enn_eq (μ : Measure α) (u : α → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    eLpNorm u (ENNReal.ofReal r) μ = (∫⁻ x, u x ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  simp only [enorm_eq_self]

/-- `‖u^m‖_{r/m} = ‖u‖_r^m`. -/
lemma eLpNorm_pow_enn (μ : Measure α) (u : α → ℝ≥0∞) (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 < r) :
    eLpNorm (fun x => u x ^ m) (ENNReal.ofReal (r / m)) μ = eLpNorm u (ENNReal.ofReal r) μ ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := eLpNorm_enorm_rpow (μ := μ) (p := ENNReal.ofReal (r / m)) u hm0
  simp only [enorm_eq_self] at h
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm0.ne'] at h
  simp only [ENNReal.rpow_natCast] at h
  exact h

/-- Hölder for `ℝ≥0∞`-valued functions. -/
lemma holder_enn (μ : Measure α) (u v : α → ℝ≥0∞) (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (a b r : ℝ) (hr : 0 < r) (hra : r < a) (h : 1 / r = 1 / a + 1 / b) :
    eLpNorm (fun x => u x * v x) (ENNReal.ofReal r) μ ≤
      eLpNorm u (ENNReal.ofReal a) μ * eLpNorm v (ENNReal.ofReal b) μ := by
  have ha : 0 < a := hr.trans hra
  have hb : 0 < b := by
    have h1 : 1 / a < 1 / r := one_div_lt_one_div_of_lt hr hra
    have h2 : 0 < 1 / b := by linarith
    exact one_div_pos.mp h2
  rw [eLpNorm_enn_eq μ _ r hr, eLpNorm_enn_eq μ _ a ha, eLpNorm_enn_eq μ _ b hb]
  exact ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr hra h μ hu hv

lemma eLpNorm_const_mul_enn (μ : Measure α) (c : ℝ≥0∞) (hc : c ≠ ∞) (u : α → ℝ≥0∞) (r : ℝ)
    (hr : 0 < r) :
    eLpNorm (fun x => c * u x) (ENNReal.ofReal r) μ = c * eLpNorm u (ENNReal.ofReal r) μ := by
  rw [eLpNorm_enn_eq μ _ r hr, eLpNorm_enn_eq μ _ r hr]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Mixed norms with equal exponents commute (Tonelli). -/
lemma eLpNorm_swap {β : Type*} [MeasurableSpace β] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → ε)
    (hf : AEMeasurable (fun p : α × β => ‖f p.1 p.2‖ₑ) (μ.prod ν)) (r : ℝ) (hr : 0 < r) :
    eLpNorm (fun a => eLpNorm (f a) (ENNReal.ofReal r) ν) (ENNReal.ofReal r) μ =
      eLpNorm (fun b => eLpNorm (fun a => f a b) (ENNReal.ofReal r) μ) (ENNReal.ofReal r) ν := by
  rw [eLpNorm_enn_eq μ _ r hr, eLpNorm_enn_eq ν _ r hr]
  have e1 : ∀ a, eLpNorm (f a) (ENNReal.ofReal r) ν ^ r = ∫⁻ b, ‖f a b‖ₑ ^ r ∂ν := by
    intro a
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
      ENNReal.rpow_one]
  have e2 : ∀ b, eLpNorm (fun a => f a b) (ENNReal.ofReal r) μ ^ r = ∫⁻ a, ‖f a b‖ₑ ^ r ∂μ := by
    intro b
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
      ENNReal.rpow_one]
  simp_rw [e1, e2]
  rw [lintegral_lintegral_swap (hf.pow_const r)]

end Generic

instance instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

instance instSCMat (n : ℕ) : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instSFiniteBulk {n : ℕ} (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) :
    SFinite (bulkLawOn W φ) := by
  unfold bulkLawOn subGauss; infer_instance

lemma continuous_flatFluct {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) :
    Continuous (fun p : Mat n × (Vec n × Mat n) => flatFluct E y p.2.1 p.1 p.2.2) := by
  unfold flatFluct flatQ center bilin cMat cplx
  fun_prop

lemma continuous_bulkV {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (j : ℕ) :
    Continuous (fun p : (Mat n × Vec n) × (Vec n × (Vec n × Mat n)) =>
      bulkV Eᗮ (cplx y (E.starProjection p.1.2)) p.2.1 p.2.2.1 p.1.1 p.2.2.2 ^ j) := by
  unfold bulkV bilin cMat cplx
  fun_prop


lemma measurable_symOfRaw (n : ℕ) : Measurable (symOfRaw n) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [symOfRaw]
  split_ifs <;> fun_prop

instance instProbGoe (n : ℕ) : IsProbabilityMeasure (goe n) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw n).aemeasurable

lemma ae_symm (n : ℕ) : ∀ᵐ G ∂(goe n), G.IsSymm := by
  have hS : MeasurableSet {G : Mat n | G.IsSymm} := by
    have : {G : Mat n | G.IsSymm} = ⋂ i, ⋂ j, {G : Mat n | G j i = G i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm, ← Matrix.ext_iff,
        Matrix.transpose_apply]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  unfold goe
  rw [ae_map_iff (measurable_symOfRaw n).aemeasurable hS]
  refine Filter.Eventually.of_forall fun g => ?_
  ext i j
  simp only [Matrix.transpose_apply, symOfRaw]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.ne', not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne, h.ne', not_lt.mpr h.le]

lemma measurable_nu {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (j : ℕ) :
    Measurable (fun p : Mat n × Vec n => tiltedMoment E φ j y (E.starProjection p.2) p.1) := by
  unfold tiltedMoment
  have h := (continuous_bulkV E y j).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right
    (ν := (bulkLawOn Eᗮ φ).prod ((gaussVec n).prod (goe n))) h).measurable

lemma measurable_e {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (l : ℝ) (hl : 0 < l) :
    Measurable (fun G : Mat n => eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2)
      (ENNReal.ofReal l) ((gaussVec n).prod (goe n))) := by
  have : (fun G : Mat n => eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2)
      (ENNReal.ofReal l) ((gaussVec n).prod (goe n))) = fun G =>
        (∫⁻ q, ‖flatFluct E y q.1 G q.2‖ₑ ^ l ∂((gaussVec n).prod (goe n))) ^ (1 / l) := by
    funext G
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hl) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hl.le]
  rw [this]
  refine Measurable.pow_const ?_ _
  exact Measurable.lintegral_prod_right'
    (((continuous_flatFluct E y).measurable.enorm).pow_const l)

lemma measurable_f {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (j : ℕ)
    (r : ℝ) (hr : 0 < r) :
    Measurable (fun G : Mat n => eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
      (ENNReal.ofReal r) (gaussVec n)) := by
  have : (fun G : Mat n => eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
      (ENNReal.ofReal r) (gaussVec n)) = fun G =>
        (∫⁻ Z, ‖tiltedMoment E φ j y (E.starProjection Z) G‖ₑ ^ r ∂(gaussVec n)) ^ (1 / r) := by
    funext G
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le]
  rw [this]
  refine Measurable.pow_const ?_ _
  exact Measurable.lintegral_prod_right' (((measurable_nu E y φ j).enorm).pow_const r)


lemma sigma_nonneg {n : ℕ} (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn W φ σ B) : 0 ≤ σ := by
  have : IsProbabilityMeasure (subGauss W) := by
    unfold subGauss; exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hint : Integrable φ (subGauss W) :=
    Integrable.of_integral_ne_zero (by rw [hφ.2.2.1]; norm_num)
  have h1 : ∫ x, φ x ∂(subGauss W) ≤ ∫ _x, Real.exp σ ∂(subGauss W) :=
    integral_mono_ae hint (integrable_const _) hφ.2.2.2.1
  rw [hφ.2.2.1, integral_const, probReal_univ, one_smul] at h1
  by_contra h
  push Not at h
  have := Real.exp_lt_exp.mpr h; rw [Real.exp_zero] at this
  linarith

lemma isProb_bulkLaw {n : ℕ} (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn W φ σ B) : IsProbabilityMeasure (bulkLawOn W φ) := by
  have : IsProbabilityMeasure (subGauss W) := by
    unfold subGauss; exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hint : Integrable φ (subGauss W) :=
    Integrable.of_integral_ne_zero (by rw [hφ.2.2.1]; norm_num)
  constructor
  unfold bulkLawOn
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hφ.2.1),
    hφ.2.2.1, ENNReal.ofReal_one]

lemma tilted_zero {n : ℕ} (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ)
    [IsProbabilityMeasure (bulkLawOn Eᗮ φ)] (a b : Vec n) (G : Mat n) :
    tiltedMoment E φ 0 a b G = 1 := by
  unfold tiltedMoment
  simp


/-- The inner Hölder step (generic form). -/
lemma inner_bound_gen {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eps : X × Y → ℂ)
    (nu : X → ℂ) (hepsm : Measurable eps) (hnum : Measurable nu) (l j : ℕ) (hl : 1 ≤ l)
    (hj : j ≤ l) (p : ℝ) (hlp : (l : ℝ) ≤ p) (h0 : j = 0 → ∀ x, ‖nu x‖ₑ = 1) :
    ∫⁻ q, ‖eps q‖ₑ ^ (l - j) * ‖nu q.1‖ₑ ∂(μ.prod ν) ≤
      eLpNorm eps (ENNReal.ofReal l) (μ.prod ν) ^ (l - j) *
        (if j = 0 then 1 else eLpNorm nu (ENNReal.ofReal (p / j)) μ) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have key1 : ∀ m : ℕ, 1 ≤ m →
      eLpNorm (fun q => ‖eps q‖ₑ ^ m) (ENNReal.ofReal (l / m)) (μ.prod ν) =
      eLpNorm eps (ENNReal.ofReal l) (μ.prod ν) ^ m := by
    intro m hm
    rw [eLpNorm_pow_enn (μ.prod ν) (fun q => ‖eps q‖ₑ) m hm l hl0, eLpNorm_enorm]
  have nuFst : ∀ r : ℝ, eLpNorm (fun q : X × Y => ‖nu q.1‖ₑ) (ENNReal.ofReal r) (μ.prod ν) =
      eLpNorm nu (ENNReal.ofReal r) μ := by
    intro r
    rw [eLpNorm_enorm]
    exact eLpNorm_comp_measurePreserving (g := nu) (f := Prod.fst) hnum.aestronglyMeasurable
      (measurePreserving_fst)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.sub_zero, if_true, mul_one]
    have h1 : ∀ q : X × Y, ‖nu q.1‖ₑ = 1 := fun q => h0 rfl q.1
    simp_rw [h1, mul_one]
    rw [← key1 l hl, div_self hl0.ne', ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]
    simp only [enorm_eq_self]
    exact le_rfl
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  simp only [hj0, if_false]
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj1
  have hpj : (1 : ℝ) ≤ p / j := by
    rw [le_div_iff₀ hj0']; have : (j : ℝ) ≤ l := by exact_mod_cast hj
    linarith
  by_cases hjl : j = l
  · subst hjl
    simp only [Nat.sub_self, pow_zero, one_mul]
    calc ∫⁻ q, ‖nu q.1‖ₑ ∂(μ.prod ν) = eLpNorm (fun q : X × Y => ‖nu q.1‖ₑ) 1 (μ.prod ν) := by
          rw [eLpNorm_one_eq_lintegral_enorm]; simp only [enorm_eq_self]
      _ = eLpNorm nu 1 μ := by rw [← ENNReal.ofReal_one, nuFst]
      _ ≤ eLpNorm nu (ENNReal.ofReal (p / j)) μ := by
          refine eLpNorm_le_eLpNorm_of_exponent_le ?_ hnum.aestronglyMeasurable
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpj
  have hjl' : j < l := lt_of_le_of_ne hj hjl
  have hlj1 : 1 ≤ l - j := by omega
  have hcast : ((l - j : ℕ) : ℝ) = (l : ℝ) - j := by rw [Nat.cast_sub hj]
  have hlj0 : (0 : ℝ) < ((l - j : ℕ) : ℝ) := by exact_mod_cast hlj1
  have hjlr : (j : ℝ) < l := by exact_mod_cast hjl'
  calc ∫⁻ q, ‖eps q‖ₑ ^ (l - j) * ‖nu q.1‖ₑ ∂(μ.prod ν)
      = eLpNorm (fun q => ‖eps q‖ₑ ^ (l - j) * ‖nu q.1‖ₑ) (ENNReal.ofReal 1) (μ.prod ν) := by
        rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]; simp only [enorm_eq_self]
    _ ≤ eLpNorm (fun q => ‖eps q‖ₑ ^ (l - j)) (ENNReal.ofReal (l / ((l - j : ℕ) : ℝ))) (μ.prod ν) *
          eLpNorm (fun q : X × Y => ‖nu q.1‖ₑ) (ENNReal.ofReal (l / j)) (μ.prod ν) := by
        refine holder_enn (μ.prod ν) _ _ (hepsm.enorm.pow_const _).aemeasurable
          (hnum.enorm.comp measurable_fst).aemeasurable _ _ 1 one_pos ?_ ?_
        · rw [lt_div_iff₀ hlj0, hcast]; linarith
        · rw [hcast]; field_simp; ring
    _ = eLpNorm eps (ENNReal.ofReal l) (μ.prod ν) ^ (l - j) *
          eLpNorm nu (ENNReal.ofReal (l / j)) μ := by rw [key1 _ hlj1, nuFst]
    _ ≤ eLpNorm eps (ENNReal.ofReal l) (μ.prod ν) ^ (l - j) *
          eLpNorm nu (ENNReal.ofReal (p / j)) μ := by
        gcongr
        refine eLpNorm_le_eLpNorm_of_exponent_le ?_ hnum.aestronglyMeasurable
        refine ENNReal.ofReal_le_ofReal ?_
        exact div_le_div_of_nonneg_right hlp hj0'.le

/-- The outer Hölder step (generic form). -/
lemma outer_term_gen {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v : α → ℝ≥0∞)
    (hu : Measurable u) (l j : ℕ) (hv : j ≠ 0 → Measurable v) (hl : 1 ≤ l) (hj : j ≤ l) (p : ℝ)
    (hlp : (l : ℝ) ≤ p) :
    eLpNorm (fun G => u G ^ (l - j) * (if j = 0 then 1 else v G)) (ENNReal.ofReal (p / l)) μ ≤
      eLpNorm u (ENNReal.ofReal p) μ ^ (l - j) *
        (if j = 0 then 1 else eLpNorm v (ENNReal.ofReal (p / j)) μ) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hp0 : 0 < p := lt_of_lt_of_le hl0 hlp
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.sub_zero, if_true, mul_one]
    rw [eLpNorm_pow_enn μ u l hl p hp0]
  simp only [hj0, if_false]
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj1
  by_cases hjl : j = l
  · subst hjl
    simp only [Nat.sub_self, pow_zero, one_mul]
    exact le_rfl
  have hjl' : j < l := lt_of_le_of_ne hj hjl
  have hlj1 : 1 ≤ l - j := by omega
  have hcast : ((l - j : ℕ) : ℝ) = (l : ℝ) - j := by rw [Nat.cast_sub hj]
  have hlj0 : (0 : ℝ) < ((l - j : ℕ) : ℝ) := by exact_mod_cast hlj1
  have hjlr : (j : ℝ) < l := by exact_mod_cast hjl'
  calc eLpNorm (fun G => u G ^ (l - j) * v G) (ENNReal.ofReal (p / l)) μ
      ≤ eLpNorm (fun G => u G ^ (l - j)) (ENNReal.ofReal (p / ((l - j : ℕ) : ℝ))) μ *
          eLpNorm v (ENNReal.ofReal (p / j)) μ := by
        refine holder_enn μ _ _ (hu.pow_const _).aemeasurable (hv hj0).aemeasurable _ _ _
          (by positivity) ?_ ?_
        · rw [hcast]; exact div_lt_div_of_pos_left hp0 (by linarith) (by linarith)
        · rw [hcast]; field_simp; ring
    _ = eLpNorm u (ENNReal.ofReal p) μ ^ (l - j) * eLpNorm v (ENNReal.ofReal (p / j)) μ := by
        rw [eLpNorm_pow_enn μ u (l - j) hlj1 p hp0]

lemma continuous_flatFluct_sec {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (G : Mat n) :
    Continuous (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) := by
  unfold flatFluct flatQ center bilin cMat cplx
  fun_prop

lemma meas_sec {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : Measurable f) (a : α) : Measurable (fun b => f (a, b)) :=
  hf.comp measurable_prodMk_left

lemma measurable_nu_sec {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (j : ℕ)
    (G : Mat n) : Measurable (fun Z => tiltedMoment E φ j y (E.starProjection Z) G) :=
  meas_sec (measurable_nu E y φ j) G

/-- Pointwise bound on the centered moment, for symmetric `G`. -/
lemma lhs_pointwise (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (hy : y ∈ E)
    (φ : Vec n → ℝ) (σ B : ℝ) (hφ : IsSGDensityOn Eᗮ φ σ B)
    [IsProbabilityMeasure (bulkLawOn Eᗮ φ)] (G : Mat n) (hG : G.IsSymm)
    (l : ℕ) (hl : 1 ≤ l) (p : ℝ) (hlp : (l : ℝ) ≤ p) :
    ‖∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 - (center E y G : ℂ)) ^ l
        ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))‖ₑ ≤
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ≥0∞) *
        (eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) (ENNReal.ofReal l)
          ((gaussVec n).prod (goe n)) ^ (l - j) *
        (if j = 0 then 1 else
          eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
            (ENNReal.ofReal (p / j)) (gaussVec n))) := by
  rw [VSPSqrt.FluctAux.fluctuation_identity n E y hy φ σ B hφ G hG l]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [enorm_mul]
  have hc : ‖(l.choose j : ℂ)‖ₑ = (l.choose j : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [hc]
  gcongr
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [enorm_mul, enorm_pow]
  exact inner_bound_gen (gaussVec n) (goe n) (fun q => flatFluct E y q.1 G q.2)
    (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
    (continuous_flatFluct_sec E y G).measurable (measurable_nu_sec E y φ j G) l j hl hjl p hlp
    (fun h0 x => by subst h0; rw [tilted_zero]; simp)

/-! ### Chi-square moments -/

lemma norm_comp_proj {n : ℕ} (E : Submodule ℝ (Vec n)) (L : StrongDual ℝ E) :
    ‖L.comp E.orthogonalProjectionOnto‖ = ‖L‖ := by
  apply le_antisymm
  · calc ‖L.comp E.orthogonalProjectionOnto‖ ≤ ‖L‖ * ‖E.orthogonalProjectionOnto‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ * 1 := by gcongr; exact E.orthogonalProjectionOnto_norm_le
      _ = ‖L‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (L.comp E.orthogonalProjectionOnto).le_opNorm (x : Vec n)
    rw [ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      at h
    simpa using h

lemma map_proj {n : ℕ} (E : Submodule ℝ (Vec n)) :
    (gaussVec n).map E.orthogonalProjectionOnto = stdGaussian E := by
  unfold gaussVec
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, norm_comp_proj]

/-- `𝔼 exp(t g²) = (1 - 2t)^{-1/2}`. -/
lemma integral_exp_sq (t : ℝ) (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = Real.sqrt (1 / (1 - 2 * t)) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h1 : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    funext x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · simp; ring
  rw [h1, integral_const_mul, integral_gaussian]
  have hb : 0 < 1 / 2 - t := by linarith
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

lemma integrable_exp_sq (t : ℝ) (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_sq t ht]
  have : 0 < 1 - 2 * t := by linarith
  positivity

lemma integral_exp_sum_sq (d : ℕ) (t : ℝ) (ht : t < 1 / 2) :
    ∫ x : Fin d → ℝ, Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun _ => gaussianReal 0 1) =
      Real.sqrt (1 / (1 - 2 * t)) ^ d := by
  have : (fun x : Fin d → ℝ => Real.exp (t * ∑ i, x i ^ 2)) =
      fun x => ∏ i, Real.exp (t * x i ^ 2) := by
    funext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [this, integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (t * x ^ 2)), integral_exp_sq t ht, Fintype.card_fin]


lemma norm_sum_basis_sq {n : ℕ} (E : Submodule ℝ (Vec n)) (x : Fin (Module.finrank ℝ E) → ℝ) :
    ‖∑ i, x i • stdOrthonormalBasis ℝ E i‖ ^ 2 = ∑ i, x i ^ 2 := by
  have h := (stdOrthonormalBasis ℝ E).sum_repr_symm (WithLp.toLp 2 x)
  simp only at h
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]

/-- pointwise: `s^p ≤ (p/t)^p e^{ts}`. -/
lemma rpow_le_exp (s p t : ℝ) (hs : 0 ≤ s) (hp : 0 < p) (ht : 0 < t) :
    s ^ p ≤ (p / t) ^ p * Real.exp (t * s) := by
  have h1 : t * s / p ≤ Real.exp (t * s / p) := by linarith [Real.add_one_le_exp (t * s / p)]
  have h2 : (t * s / p) ^ p ≤ Real.exp (t * s / p) ^ p :=
    Real.rpow_le_rpow (by positivity) h1 hp.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne'] at h2
  have h3 : s ^ p = (p / t) ^ p * (t * s / p) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma sum_sq_moment (d : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∑ i, x i ^ 2) ^ p ∂(Measure.pi fun _ => gaussianReal 0 1)
      ≤ ENNReal.ofReal ((6 * (d + 2 * p)) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set t : ℝ := p / (2 * (d + 2 * p)) with ht
  have hD : 0 < (d : ℝ) + 2 * p := by linarith
  have ht0 : 0 < t := by positivity
  have ht2 : t < 1 / 2 := by
    rw [ht, div_lt_iff₀ (by positivity)]; linarith
  have hint : Integrable (fun x : Fin d → ℝ => Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun _ => gaussianReal 0 1) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_exp_sum_sq d t ht2]
    have : 0 < 1 - 2 * t := by linarith
    positivity
  calc ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∑ i, x i ^ 2) ^ p ∂(Measure.pi fun _ => gaussianReal 0 1)
      ≤ ∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((p / t) ^ p) *
          ENNReal.ofReal (Real.exp (t * ∑ i, x i ^ 2)) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
        refine lintegral_mono fun x => ?_
        have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [ENNReal.ofReal_rpow_of_nonneg hs hp0.le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (rpow_le_exp _ p t hs hp0 ht0)
    _ = ENNReal.ofReal ((p / t) ^ p) * ENNReal.ofReal (Real.sqrt (1 / (1 - 2 * t)) ^ d) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← integral_exp_sum_sq d t ht2,
          ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    _ ≤ ENNReal.ofReal ((6 * (d + 2 * p)) ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hpt : p / t = 2 * (d + 2 * p) := by rw [ht]; field_simp
        have hdp : 0 < (d : ℝ) + p := by linarith
        have h12 : 1 - 2 * t = (d + p) / (d + 2 * p) := by rw [ht]; field_simp; ring
        have hc2 : 1 / (1 - 2 * t) = 1 + p / (d + p) := by
          rw [h12]; field_simp; ring
        have hc1 : 1 ≤ 1 / (1 - 2 * t) := by
          rw [hc2]; have : 0 ≤ p / (d + p) := by positivity
          linarith
        have hc : Real.sqrt (1 / (1 - 2 * t)) ≤ Real.exp (p / (d + p)) := by
          calc Real.sqrt (1 / (1 - 2 * t)) ≤ 1 / (1 - 2 * t) := by
                rw [Real.sqrt_le_iff]; constructor <;> nlinarith
            _ ≤ Real.exp (p / (d + p)) := by rw [hc2]; linarith [Real.add_one_le_exp (p / (d + p))]
        have hcd : Real.sqrt (1 / (1 - 2 * t)) ^ d ≤ Real.exp p := by
          calc Real.sqrt (1 / (1 - 2 * t)) ^ d ≤ Real.exp (p / (d + p)) ^ d :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hc d
            _ = Real.exp (d * (p / (d + p))) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp p := by
                apply Real.exp_le_exp.mpr
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        rw [hpt]
        calc (2 * (d + 2 * p)) ^ p * Real.sqrt (1 / (1 - 2 * t)) ^ d
            ≤ (2 * (d + 2 * p)) ^ p * Real.exp p := by gcongr
          _ = (2 * (d + 2 * p) * Real.exp 1) ^ p := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, one_mul]
          _ ≤ (6 * (d + 2 * p)) ^ p := by
              apply Real.rpow_le_rpow (by positivity) _ hp0.le
              nlinarith [Real.exp_one_lt_d9]

/-- Chi-square moments: `‖ |P_E Z|² ‖_{L^p} ≤ 6 (dim E + 2p)`. -/
lemma chi_sq_moment {n : ℕ} (E : Submodule ℝ (Vec n)) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun Z : Vec n => ‖E.starProjection Z‖ ^ 2) (ENNReal.ofReal p) (gaussVec n) ≤
      ENNReal.ofReal (6 * (Module.finrank ℝ E + 2 * p)) := by
  have hp0 : 0 < p := by linarith
  have h1 : (fun Z : Vec n => ‖E.starProjection Z‖ ^ 2) =
      (fun w : E => ‖w‖ ^ 2) ∘ E.orthogonalProjectionOnto := by
    funext Z; simp only [Function.comp, Submodule.coe_norm,
      Submodule.coe_orthogonalProjectionOnto_apply]
  rw [h1]
  rw [← eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  rw [map_proj]
  have h2 : stdGaussian E = (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1).map
      (fun x => ∑ i, x i • stdOrthonormalBasis ℝ E i) := by unfold stdGaussian; rfl
  have hm : Measurable (fun x : Fin (Module.finrank ℝ E) → ℝ =>
      ∑ i, x i • stdOrthonormalBasis ℝ E i) := by fun_prop
  rw [h2, eLpNorm_map_measure (by fun_prop) hm.aemeasurable]
  have h3 : ((fun w : E => ‖w‖ ^ 2) ∘ fun x : Fin (Module.finrank ℝ E) → ℝ =>
      ∑ i, x i • stdOrthonormalBasis ℝ E i) = fun x => ∑ i, x i ^ 2 := by
    funext x; simp only [Function.comp]; exact norm_sum_basis_sq E x
  rw [h3, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have h4 : ∀ x : Fin (Module.finrank ℝ E) → ℝ, ‖∑ i, x i ^ 2‖ₑ = ENNReal.ofReal (∑ i, x i ^ 2) := by
    intro x
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp_rw [h4]
  calc (∫⁻ x, ENNReal.ofReal (∑ i, x i ^ 2) ^ p
        ∂(Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)) ^ (1 / p)
      ≤ (ENNReal.ofReal ((6 * (Module.finrank ℝ E + 2 * p)) ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (sum_sq_moment _ p hp) (by positivity)
    _ = ENNReal.ofReal (6 * (Module.finrank ℝ E + 2 * p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
          (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]




/-- The tilted moments in `L^{p/j}(Z, G)`. -/
lemma Bj_bound {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (j : ℕ)
    (hj : 1 ≤ j) (p : ℝ) (hp : (j : ℝ) ≤ p) (c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (h : ∀ b ∈ E, eLpNorm (fun G => tiltedMoment E φ j y b G) (ENNReal.ofReal (p / j)) (goe n) ≤
      ENNReal.ofReal ((c * (A + ‖b‖ ^ 2)) ^ j)) :
    eLpNorm (fun G => eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
        (ENNReal.ofReal (p / j)) (gaussVec n)) (ENNReal.ofReal (p / j)) (goe n) ≤
      ENNReal.ofReal ((c * (A + 6 * (Module.finrank ℝ E + 2 * p))) ^ j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp1 : 1 ≤ p := hj1.trans hp
  have hp0 : 0 < p := by linarith
  have hr : 0 < p / j := by positivity
  rw [eLpNorm_swap (goe n) (gaussVec n)
    (fun G Z => tiltedMoment E φ j y (E.starProjection Z) G) ?_ (p / j) hr]
  swap
  · exact ((measurable_nu E y φ j).enorm).aemeasurable
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have hbound : eLpNorm (fun Z : Vec n => ENNReal.ofReal (c * (A + ‖E.starProjection Z‖ ^ 2)))
      (ENNReal.ofReal p) (gaussVec n) ≤ ENNReal.ofReal (c * (A + 6 * (d + 2 * p))) := by
    have e1 : (fun Z : Vec n => ENNReal.ofReal (c * (A + ‖E.starProjection Z‖ ^ 2))) =
        fun Z => ‖(c • ((fun _ : Vec n => A) + fun Z : Vec n => ‖E.starProjection Z‖ ^ 2)) Z‖ₑ := by
      funext Z
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e1, eLpNorm_enorm, eLpNorm_const_smul]
    have hadd := eLpNorm_add_le (μ := gaussVec n) (p := ENNReal.ofReal p)
      (f := fun _ : Vec n => A) (g := fun Z : Vec n => ‖E.starProjection Z‖ ^ 2)
      aestronglyMeasurable_const (by fun_prop)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
    have hconst : eLpNorm (fun _ : Vec n => A) (ENNReal.ofReal p) (gaussVec n) = ENNReal.ofReal A := by
      rw [eLpNorm_const' _ (by simpa using hp0) ENNReal.ofReal_ne_top, measure_univ,
        ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hA]
    rw [hconst] at hadd
    calc ‖c‖ₑ * eLpNorm ((fun _ : Vec n => A) + fun Z : Vec n => ‖E.starProjection Z‖ ^ 2)
          (ENNReal.ofReal p) (gaussVec n)
        ≤ ENNReal.ofReal c * (ENNReal.ofReal A + ENNReal.ofReal (6 * (d + 2 * p))) := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc]
          gcongr
          exact hadd.trans (by gcongr; exact chi_sq_moment E p hp1)
      _ = ENNReal.ofReal (c * (A + 6 * (d + 2 * p))) := by
          rw [← ENNReal.ofReal_add hA (by positivity), ← ENNReal.ofReal_mul hc]
  calc eLpNorm (fun Z => eLpNorm (fun G => tiltedMoment E φ j y (E.starProjection Z) G)
        (ENNReal.ofReal (p / j)) (goe n)) (ENNReal.ofReal (p / j)) (gaussVec n)
      ≤ eLpNorm (fun Z => ENNReal.ofReal (c * (A + ‖E.starProjection Z‖ ^ 2)) ^ j)
          (ENNReal.ofReal (p / j)) (gaussVec n) := by
        refine eLpNorm_mono_enorm fun Z => ?_
        simp only [enorm_eq_self]
        rw [← ENNReal.ofReal_pow (by positivity)]
        exact h _ (Submodule.starProjection_apply_mem E Z)
    _ = eLpNorm (fun Z : Vec n => ENNReal.ofReal (c * (A + ‖E.starProjection Z‖ ^ 2)))
          (ENNReal.ofReal p) (gaussVec n) ^ j :=
        eLpNorm_pow_enn (gaussVec n) _ j hj p hp0
    _ ≤ ENNReal.ofReal (c * (A + 6 * (d + 2 * p))) ^ j := by gcongr
    _ = ENNReal.ofReal ((c * (A + 6 * (d + 2 * p))) ^ j) := by
        rw [ENNReal.ofReal_pow (by positivity)]

/-! ### The main bound -/

theorem component_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ),
      y ∈ E → IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (fun G : Mat n =>
            ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
                (center E y G : ℂ)) ^ l
              ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))))
          (ENNReal.ofReal (p / l)) (goe n) ≤
          ENNReal.ofReal ((C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l) := by
  obtain ⟨C₂, hC₂, h42⟩ := VSPSqrt.lemma_4_2
  obtain ⟨C₃, hC₃, h43⟩ := VSPSqrt.lemma_4_3
  refine ⟨2 * (C₂ + 13 * C₃), by positivity, ?_⟩
  intro n E y φ σ hy hφ k l hl hlk p hp
  have hσ : 0 ≤ σ := sigma_nonneg _ _ _ _ hφ
  have := isProb_bulkLaw _ _ _ _ hφ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlk' : (l : ℝ) ≤ 2 * k := by exact_mod_cast hlk
  have hlp : (l : ℝ) ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hX0 : 0 ≤ σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p := by positivity
  have hpl : (1 : ℝ) ≤ p / l := by rw [le_div_iff₀ hl0]; linarith
  -- the constant `K = C' l X`
  have hK0 : 0 ≤ (C₂ + 13 * C₃) * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p) :=
    by positivity
  -- the flat fluctuation norm
  have hem : Measurable (fun G : Mat n => eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2)
      (ENNReal.ofReal l) ((gaussVec n).prod (goe n))) := measurable_e E y l hl0
  have he : eLpNorm (fun G : Mat n => eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2)
      (ENNReal.ofReal l) ((gaussVec n).prod (goe n))) (ENNReal.ofReal p) (goe n) ≤
      ENNReal.ofReal ((C₂ + 13 * C₃) * l *
        (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) := by
    refine (h42 n E y hy l p (by exact_mod_cast hl) hlp).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hl0.le) (by linarith)
      (by positivity) (by positivity)
  -- the tilted moments
  have hB : ∀ j ∈ Finset.range (l + 1),
      (if j = 0 then 1 else eLpNorm (fun G : Mat n =>
        eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
          (ENNReal.ofReal (p / j)) (gaussVec n)) (ENNReal.ofReal (p / j)) (goe n)) ≤
      ENNReal.ofReal ((C₂ + 13 * C₃) * l *
        (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ j := by
    intro j hj
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hj0
    · simp [hj0]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hjl' : (j : ℝ) ≤ l := by exact_mod_cast hjl
    have hj0' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hjp : (j : ℝ) ≤ p := by linarith
    refine (Bj_bound E y φ j hj1 p hjp (C₃ * j) (σ + ‖y‖ ^ 2 + (k : ℝ) ^ 2 + p)
      (by positivity) (by positivity) (fun b hb => ?_)).trans ?_
    · refine (h43 n E φ σ hφ k y b hy hb j hj1 (by omega) p hp).trans (le_of_eq ?_)
      congr 2; ring
    · rw [← ENNReal.ofReal_pow hK0]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      calc C₃ * j * (σ + ‖y‖ ^ 2 + (k : ℝ) ^ 2 + p + 6 * (Module.finrank ℝ E + 2 * p))
          ≤ (C₃ * l) * (13 * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hjl' hC₃.le) (by nlinarith)
              (by positivity) (by positivity)
        _ ≤ (C₂ + 13 * C₃) * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p) := by
            have : 0 ≤ C₂ * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p) :=
              by positivity
            nlinarith
  set K : ℝ≥0∞ := ENNReal.ofReal ((C₂ + 13 * C₃) * l *
        (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) with hK
  set e : Mat n → ℝ≥0∞ := fun G => eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2)
      (ENNReal.ofReal l) ((gaussVec n).prod (goe n)) with he_def
  set v : ℕ → Mat n → ℝ≥0∞ := fun j G =>
      eLpNorm (fun Z => tiltedMoment E φ j y (E.starProjection Z) G)
        (ENNReal.ofReal (p / j)) (gaussVec n) with hv_def
  have hvm : ∀ j : ℕ, j ≠ 0 → Measurable (v j) := by
    intro j hj
    have hj0' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    exact measurable_f E y φ j (p / j) (by positivity)
  have hsm : ∀ j ∈ Finset.range (l + 1), AEStronglyMeasurable
      (fun G => (l.choose j : ℝ≥0∞) * (e G ^ (l - j) * (if j = 0 then 1 else v j G))) (goe n) := by
    intro j _
    refine Measurable.aestronglyMeasurable ?_
    by_cases hj : j = 0
    · simp only [hj, if_true]; exact measurable_const.mul ((hem.pow_const _).mul measurable_const)
    · simp only [hj, if_false]; exact measurable_const.mul ((hem.pow_const _).mul (hvm j hj))
  calc _ ≤ eLpNorm (fun G => ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ≥0∞) *
          (e G ^ (l - j) * (if j = 0 then 1 else v j G))) (ENNReal.ofReal (p / l)) (goe n) := by
        refine eLpNorm_mono_enorm_ae ((ae_symm n).mono fun G hG => ?_)
        rw [enorm_eq_self]
        exact lhs_pointwise n E y hy φ σ B1 hφ G hG l hl p hlp
    _ ≤ ∑ j ∈ Finset.range (l + 1), eLpNorm (fun G => (l.choose j : ℝ≥0∞) *
          (e G ^ (l - j) * (if j = 0 then 1 else v j G))) (ENNReal.ofReal (p / l)) (goe n) := by
        have h := eLpNorm_sum_le (μ := goe n) (p := ENNReal.ofReal (p / l))
          (s := Finset.range (l + 1))
          (f := fun j G => (l.choose j : ℝ≥0∞) * (e G ^ (l - j) * (if j = 0 then 1 else v j G)))
          hsm (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpl)
        convert h using 2
        all_goals first
          | rfl
          | (funext G; simp only [Finset.sum_apply])
    _ = ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ≥0∞) * eLpNorm (fun G =>
          e G ^ (l - j) * (if j = 0 then 1 else v j G)) (ENNReal.ofReal (p / l)) (goe n) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact eLpNorm_const_mul_enn _ _ (ENNReal.natCast_ne_top _) _ _ (by positivity)
    _ ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ≥0∞) * (K ^ (l - j) * K ^ j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        gcongr
        refine (outer_term_gen (goe n) e (v j) hem l j (hvm j) hl hjl p hlp).trans ?_
        gcongr
        exact hB j hj
    _ = ENNReal.ofReal ((2 * (C₂ + 13 * C₃) * l *
          (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l) := by
        have h1 : ∀ j ∈ Finset.range (l + 1), (l.choose j : ℝ≥0∞) * (K ^ (l - j) * K ^ j) =
            (l.choose j : ℝ≥0∞) * K ^ l := by
          intro j hj
          rw [pow_sub_mul_pow K (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
          Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, hK]
        have h2 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
          intro x; rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [h2, ← ENNReal.ofReal_pow (by positivity)]
        congr 2
        ring

end VSPSqrt.CompBoundAux



open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt

section Generic

/-- The conditional expectation given the first coordinate of a composition product is the
kernel integral. -/
lemma condExp_compProd_fst {X R : Type*} [mX : MeasurableSpace X] [MeasurableSpace R]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X R) [IsMarkovKernel κ]
    {f : X × R → ℂ} (hf : Integrable f (μ ⊗ₘ κ)) (hfm : StronglyMeasurable f) :
    (fun z : X × R => ∫ r, f (z.1, r) ∂(κ z.1)) =ᵐ[μ ⊗ₘ κ]
      (μ ⊗ₘ κ)[f | mX.comap Prod.fst] := by
  have hm : mX.comap Prod.fst ≤ (inferInstance : MeasurableSpace (X × R)) :=
    measurable_fst.comap_le
  have hh : StronglyMeasurable (fun x => ∫ r, f (x, r) ∂(κ x)) :=
    hfm.integral_kernel_prod_right'
  have hhint : Integrable (fun x => ∫ r, f (x, r) ∂(κ x)) μ := hf.integral_compProd
  have hgint : Integrable (fun z : X × R => ∫ r, f (z.1, r) ∂(κ z.1)) (μ ⊗ₘ κ) := by
    have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
    have := hhint
    rw [← hfst] at this
    exact (integrable_map_measure hh.aestronglyMeasurable measurable_fst.aemeasurable).1 this
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun s _ _ => hgint.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨s', hs', rfl⟩ := hs
    have hset : Prod.fst ⁻¹' s' = s' ×ˢ (Set.univ : Set R) := by ext; simp
    rw [hset, Measure.setIntegral_compProd hs' MeasurableSet.univ hgint.integrableOn,
      Measure.setIntegral_compProd hs' MeasurableSet.univ hf.integrableOn]
    simp [Measure.restrict_univ, integral_const]
  · exact (hh.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable

/-- Lebesgue integrals split over a finite measurable partition. -/
lemma lintegral_partition {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Function.onFun Disjoint S))
    (hU : ⋃ i, S i = Set.univ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑ i, ∫⁻ x in S i, f x ∂μ := by
  have h := lintegral_iUnion (μ := μ) hS hd f
  rw [hU, Measure.restrict_univ, tsum_fintype] at h
  exact h

lemma measure_partition {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Function.onFun Disjoint S))
    (hU : ⋃ i, S i = Set.univ) (V : Set α) (hV : MeasurableSet V) :
    μ V = ∑ i, μ (V ∩ S i) := by
  have h := lintegral_partition μ S hS hd hU (V.indicator 1)
  rw [lintegral_indicator_one hV] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_one hV, Measure.restrict_apply hV]

/-- Binomial expansion of the centred moments around the real part of the mean. -/
lemma binom_center {R : Type*} [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν]
    (f : R → ℂ) (hf : FluctAux.AM ν f) (c : ℝ) (l : ℕ) :
    ∫ r, (f r - ((∫ r', f r' ∂ν).re : ℂ)) ^ l ∂ν =
      ∑ s ∈ Finset.range (l + 1), (∫ r, (f r - c) ^ s ∂ν) *
        (-(((∫ r, (f r - c) ∂ν).re : ℝ) : ℂ)) ^ (l - s) * (l.choose s : ℂ) := by
  have hint1 : Integrable f ν := by
    have h1 : MemLp f 1 ν := by simpa using hf 1
    exact memLp_one_iff_integrable.1 h1
  have hmean : ∫ r, (f r - c) ∂ν = (∫ r, f r ∂ν) - c := by
    rw [integral_sub hint1 (integrable_const _)]
    simp
  have hdecomp : ∀ r, f r - ((∫ r', f r' ∂ν).re : ℂ) =
      (f r - c) + (-(((∫ r, (f r - c) ∂ν).re : ℝ) : ℂ)) := by
    intro r
    rw [hmean]
    simp only [sub_re, ofReal_re, ofReal_sub]
    ring
  simp_rw [hdecomp, add_pow]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_mul_const, integral_mul_const]
  · intro s _
    have hAM : FluctAux.AM ν (fun r => (f r - c) ^ s) :=
      FluctAux.am_pow (FluctAux.am_sub hf (FluctAux.am_const _)) s
    have hi : Integrable (fun r => (f r - c) ^ s) ν := by
      have h1 : MemLp (fun r => (f r - c) ^ s) 1 ν := by simpa using hAM 1
      exact memLp_one_iff_integrable.1 h1
    exact (hi.mul_const _).mul_const _

end Generic

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt

/-- Component decompositions of the (normalized) Gaussian restricted to the Alice sides
`A_i` of a complete partition, as provided by Theorem 5.2. -/
structure Dec {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d) where
  Ω' : Fin T.m → Type
  ms : ∀ i, MeasurableSpace (Ω' i)
  π : ∀ i, Measure (Ω' i)
  E : ∀ i, Ω' i → Submodule ℝ (Vec n)
  y : ∀ i, Ω' i → Vec n
  φ : ∀ i, Ω' i → Vec n → ℝ
  σ : ∀ i, Ω' i → ℝ
  prob : ∀ i, IsProbabilityMeasure (π i)
  comp : ∀ i ω, y i ω ∈ E i ω ∧ IsSGDensityOn (E i ω)ᗮ (φ i ω) (σ i ω) 5
  meas : ∀ i (S : Set (Vec n)), MeasurableSet S →
    Measurable (fun ω => componentLaw (E i ω) (y i ω) (φ i ω) S)
  dec : ∀ i (S : Set (Vec n)), MeasurableSet S →
    gaussVec n (T.A i ∩ S) =
      gaussVec n (T.A i) * ∫⁻ ω, componentLaw (E i ω) (y i ω) (φ i ω) S ∂(π i)
  measC : ∀ i, Measurable (fun ω => σ i ω + ‖y i ω‖ ^ 2 + (Module.finrank ℝ (E i ω) : ℝ))
  mom : ∀ i (u : ℝ), 1 ≤ u →
    eLpNorm (fun ω => σ i ω + ‖y i ω‖ ^ 2 + (Module.finrank ℝ (E i ω) : ℝ))
      (ENNReal.ofReal u) (π i) ≤
      ENNReal.ofReal (4 * Real.log (1 / (gaussVec n (T.A i)).toReal) + 8 * u)

attribute [instance] Dec.ms Dec.prob

variable {n d : ℕ} {T : RectPartition (Vec n) (Mat n) d}

/-! ### Partition facts -/

lemma cells_disjoint (T : RectPartition (Vec n) (Mat n) d) :
    Pairwise (Function.onFun Disjoint (fun i => T.A i ×ˢ T.B i)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun p hpi hpj => hij ?_
  obtain ⟨k, _, hk⟩ := T.existsUnique p.1 p.2
  exact (hk i ⟨hpi.1, hpi.2⟩).trans (hk j ⟨hpj.1, hpj.2⟩).symm

lemma cells_cover (T : RectPartition (Vec n) (Mat n) d) :
    ⋃ i, T.A i ×ˢ T.B i = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨k, hk, _⟩ := T.existsUnique p.1 p.2
  exact Set.mem_iUnion.2 ⟨k, hk⟩

lemma cells_meas (T : RectPartition (Vec n) (Mat n) d) (i : Fin T.m) :
    MeasurableSet (T.A i ×ˢ T.B i) := (T.measurableSet_A i).prod (T.measurableSet_B i)

lemma gaussPair_cell (T : RectPartition (Vec n) (Mat n) d) (i : Fin T.m) :
    gaussPair n (T.A i ×ˢ T.B i) = gaussVec n (T.A i) * goe n (T.B i) := by
  unfold gaussPair; rw [Measure.prod_prod]

instance instProbGaussPair (n : ℕ) : IsProbabilityMeasure (gaussPair n) := by
  unfold gaussPair; infer_instance

lemma sum_cells (T : RectPartition (Vec n) (Mat n) d) :
    ∑ i, gaussVec n (T.A i) * goe n (T.B i) = 1 := by
  have h := measure_partition (gaussPair n) _ (cells_meas T) (cells_disjoint T) (cells_cover T)
    Set.univ MeasurableSet.univ
  simp only [measure_univ, Set.univ_inter, gaussPair_cell] at h
  exact h.symm

/-! ### The law of (cell, G) -/

/-- The law of `(i, G)`: cell `i` with probability `γ(A_i) GOE(B_i)` and `G ∼ GOE | B_i`. -/
noncomputable def cellG (T : RectPartition (Vec n) (Mat n) d) : Measure (Fin T.m × Mat n) :=
  ∑ i, (gaussVec n (T.A i)) • ((Measure.dirac i).prod ((goe n).restrict (T.B i)))

lemma lintegral_cellG (T : RectPartition (Vec n) (Mat n) d) (h : Fin T.m × Mat n → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ c, h c ∂(cellG T) = ∑ i, gaussVec n (T.A i) * ∫⁻ G in T.B i, h (i, G) ∂(goe n) := by
  unfold cellG
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, Measure.dirac_prod, lintegral_map hh measurable_prodMk_left]
  rfl

instance instProbCellG (T : RectPartition (Vec n) (Mat n) d) : IsProbabilityMeasure (cellG T) := by
  constructor
  have h := lintegral_cellG T (fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h
  rw [h]
  simpa using sum_cells T

/-! ### The probability space -/

variable (D : Dec T)

/-- The law of the component `(i, ω)`. -/
noncomputable def cl (i : Fin T.m) (ω : D.Ω' i) : Measure (Vec n) :=
  componentLaw (D.E i ω) (D.y i ω) (D.φ i ω)

instance instProbCl (i : Fin T.m) (ω : D.Ω' i) : IsProbabilityMeasure (cl D i ω) := by
  have := CompBoundAux.isProb_bulkLaw _ _ _ _ (D.comp i ω).2
  unfold cl componentLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma measurable_cl (i : Fin T.m) : Measurable (cl D i) :=
  Measure.measurable_of_measurable_coe _ fun S hS => D.meas i S hS

/-- The conditioning variables `(ω⃗, i, G)`. -/
abbrev XT := (∀ i, D.Ω' i) × (Fin T.m × Mat n)

/-- The fresh variables `(Y, Z, G')`. -/
abbrev RT (n : ℕ) := Vec n × (Vec n × Mat n)

noncomputable def muX : Measure (XT D) := (Measure.pi D.π).prod (cellG T)

instance instProbMuX : IsProbabilityMeasure (muX D) := by
  unfold muX; infer_instance

lemma measurable_clX : Measurable (fun x : XT D => cl D x.2.1 (x.1 x.2.1)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h2 : Measurable (fun q : XT D × Fin T.m => cl D q.2 (q.1.1 q.2) S) := by
    refine measurable_from_prod_countable_left fun j => ?_
    exact (D.meas j S hS).comp ((measurable_pi_apply j).comp measurable_fst)
  exact h2.comp (measurable_id.prodMk (measurable_fst.comp measurable_snd))

noncomputable def kY : Kernel (XT D) (Vec n) :=
  ⟨fun x => cl D x.2.1 (x.1 x.2.1), measurable_clX D⟩

instance instMarkovKY : IsMarkovKernel (kY D) :=
  ⟨fun x => by unfold kY; simp only [Kernel.coe_mk]; infer_instance⟩

noncomputable def kap : Kernel (XT D) (RT n) :=
  kY D ×ₖ Kernel.const (XT D) ((gaussVec n).prod (goe n))

instance instMarkovKap : IsMarkovKernel (kap D) := by
  unfold kap; infer_instance

lemma kap_apply (x : XT D) :
    kap D x = (cl D x.2.1 (x.1 x.2.1)).prod ((gaussVec n).prod (goe n)) := by
  unfold kap; rw [Kernel.prod_apply]; rfl

/-- The big probability space. -/
noncomputable def PP : Measure (XT D × RT n) := muX D ⊗ₘ kap D

instance instProbPP : IsProbabilityMeasure (PP D) := by
  unfold PP; infer_instance

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt

variable {n d : ℕ} {T : RectPartition (Vec n) (Mat n) d} (D : Dec T)

/-- `Ψ(z) = ((Y, G), (Z, G'))`. -/
def Psi (z : XT D × RT n) : (Vec n × Mat n) × (Vec n × Mat n) := ((z.2.1, z.1.2.2), z.2.2)

lemma measurable_Psi : Measurable (Psi D) := by unfold Psi; fun_prop

/-- The full Gaussian law of `((Y, G), (Z, G'))`. -/
noncomputable def Gam (n : ℕ) : Measure ((Vec n × Mat n) × (Vec n × Mat n)) :=
  (gaussPair n).prod ((gaussVec n).prod (goe n))

instance instProbGam (n : ℕ) : IsProbabilityMeasure (Gam n) := by unfold Gam; infer_instance

/-- The event that the cell index equals `i`. -/
def Scell (i : Fin T.m) : Set (XT D × RT n) := {z | z.1.2.1 = i}

lemma measurableSet_Scell (i : Fin T.m) : MeasurableSet (Scell D i) := by
  unfold Scell
  exact (measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton i)

lemma Scell_disjoint : Pairwise (Function.onFun Disjoint (Scell D)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun z hi hj => hij ?_
  simp only [Scell, Set.mem_ofPred_eq] at hi hj
  exact hi.symm.trans hj

lemma Scell_cover : ⋃ i, Scell D i = Set.univ :=
  Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z.1.2.1, rfl⟩

lemma dec_lintegral (i : Fin T.m) (h : Vec n → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ Y in T.A i, h Y ∂(gaussVec n) =
      gaussVec n (T.A i) * ∫⁻ ω, ∫⁻ Y, h Y ∂(cl D i ω) ∂(D.π i) := by
  have hmeq : (gaussVec n).restrict (T.A i) =
      gaussVec n (T.A i) • (D.π i).bind (cl D i) := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply,
      Measure.bind_apply hS (measurable_cl D i).aemeasurable, Set.inter_comm, D.dec i S hS,
      smul_eq_mul]
    rfl
  rw [hmeq, lintegral_smul_measure,
    Measure.lintegral_bind (measurable_cl D i).aemeasurable hh.aemeasurable]
  rfl

/-- The kernel `x ↦ law of the component of cell `i`` (frozen cell index). -/
noncomputable def kYi (i : Fin T.m) : Kernel (XT D) (Vec n) :=
  ⟨fun x => cl D i (x.1 i), (measurable_cl D i).comp ((measurable_pi_apply i).comp measurable_fst)⟩

instance instMarkovKYi (i : Fin T.m) : IsMarkovKernel (kYi D i) :=
  ⟨fun x => by unfold kYi; simp only [Kernel.coe_mk]; infer_instance⟩

lemma PP_cell (i : Fin T.m) (U : Set ((Vec n × Mat n) × (Vec n × Mat n)))
    (hU : MeasurableSet U) :
    PP D (Scell D i ∩ Psi D ⁻¹' U) = Gam n ((T.A i ×ˢ T.B i) ×ˢ Set.univ ∩ U) := by
  set ρ2 := (gaussVec n).prod (goe n) with hρ2
  set hp : Vec n × Mat n → ℝ≥0∞ := fun p => ρ2 (Prod.mk p ⁻¹' U) with hhp
  have hpm : Measurable hp := measurable_measure_prodMk_left hU
  -- right-hand side
  have hR : Gam n ((T.A i ×ˢ T.B i) ×ˢ Set.univ ∩ U) =
      ∫⁻ G in T.B i, ∫⁻ Y in T.A i, hp (Y, G) ∂(gaussVec n) ∂(goe n) := by
    unfold Gam
    rw [Measure.prod_apply (((cells_meas T i).prod MeasurableSet.univ).inter hU)]
    have h1 : ∀ p : Vec n × Mat n, ρ2 (Prod.mk p ⁻¹' ((T.A i ×ˢ T.B i) ×ˢ Set.univ ∩ U)) =
        (T.A i ×ˢ T.B i).indicator hp p := by
      intro p
      by_cases hp' : p ∈ T.A i ×ˢ T.B i
      · rw [Set.indicator_of_mem hp']
        congr 1
        ext r; simp [hp']
      · rw [Set.indicator_of_notMem hp']
        have : Prod.mk p ⁻¹' ((T.A i ×ˢ T.B i) ×ˢ Set.univ ∩ U) = ∅ := by
          ext r; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
            and_true, Set.mem_empty_iff_false, iff_false, not_and]
          intro h; exact absurd (Set.mk_mem_prod h.1 h.2) hp'
        rw [this, measure_empty]
    refine (lintegral_congr fun p => h1 p).trans ?_
    rw [lintegral_indicator (cells_meas T i)]
    unfold gaussPair
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hpm.aemeasurable]
  rw [hR]
  -- left-hand side
  have hmeasV : MeasurableSet (Scell D i ∩ Psi D ⁻¹' U) :=
    (measurableSet_Scell D i).inter (measurable_Psi D hU)
  unfold PP
  rw [Measure.compProd_apply hmeasV]
  set F : XT D → ℝ≥0∞ := {x : XT D | x.2.1 = i}.indicator
    (fun x => ∫⁻ Y, hp (Y, x.2.2) ∂(cl D i (x.1 i))) with hF
  have hFeq : ∀ x : XT D, kap D x (Prod.mk x ⁻¹' (Scell D i ∩ Psi D ⁻¹' U)) = F x := by
    rintro ⟨ω, j, G⟩
    by_cases hj : j = i
    · subst hj
      rw [hF, Set.indicator_of_mem (by simp), kap_apply]
      rw [Measure.prod_apply]
      · refine lintegral_congr fun Y => ?_
        show ρ2 _ = ρ2 _
        congr 1
        ext r; simp [Scell, Psi]
      · have : Prod.mk ((ω, (j, G)) : XT D) ⁻¹' (Scell D j ∩ Psi D ⁻¹' U) =
            (fun r : RT n => ((r.1, G), r.2)) ⁻¹' U := by
          ext r; simp [Scell, Psi]
        rw [this]; exact (by fun_prop : Measurable (fun r : RT n => ((r.1, G), r.2))) hU
    · rw [hF, Set.indicator_of_notMem (by simpa using hj)]
      have : Prod.mk ((ω, (j, G)) : XT D) ⁻¹' (Scell D i ∩ Psi D ⁻¹' U) = ∅ := by
        ext r; simp [Scell, hj]
      rw [this, measure_empty]
  simp_rw [hFeq]
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ ((measurable_fst.comp measurable_snd)
      (measurableSet_singleton i))
    exact Measurable.lintegral_kernel_prod_right' (κ := kYi D i)
      (f := fun q : XT D × Vec n => hp (q.2, q.1.2.2)) (by fun_prop)
  unfold muX
  rw [lintegral_prod_symm _ hFm.aemeasurable]
  rw [lintegral_cellG T _ (hFm.lintegral_prod_left')]
  rw [Finset.sum_eq_single i]
  · rw [← lintegral_const_mul' _ _ (measure_ne_top _ _)]
    refine setLIntegral_congr_fun (T.measurableSet_B i) fun G _ => ?_
    simp only [hF, Set.mem_ofPred_eq, Set.indicator_of_mem]
    have hg : Measurable (fun ω : D.Ω' i => ∫⁻ Y, hp (Y, G) ∂(cl D i ω)) :=
      Measurable.lintegral_kernel (κ := ⟨cl D i, measurable_cl D i⟩)
        (f := fun Y => hp (Y, G)) (by fun_prop)
    rw [(measurePreserving_eval D.π i).lintegral_comp hg]
    rw [dec_lintegral D i _ (by fun_prop)]
  · intro j _ hj
    have : ∀ G ω, F (ω, (j, G)) = 0 := by
      intro G ω; rw [hF, Set.indicator_of_notMem (by simpa using hj)]
    simp [this]
  · simp

lemma PP_map : (PP D).map (Psi D) = Gam n := by
  ext U hU
  rw [Measure.map_apply (measurable_Psi D) hU,
    measure_partition (PP D) (Scell D) (measurableSet_Scell D) (Scell_disjoint D) (Scell_cover D)
      _ (measurable_Psi D hU),
    measure_partition (Gam n) (fun i => (T.A i ×ˢ T.B i) ×ˢ (Set.univ : Set (Vec n × Mat n)))
      (fun i => (cells_meas T i).prod MeasurableSet.univ) ?_ ?_ U hU]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.inter_comm, PP_cell D i U hU, Set.inter_comm]
  · intro i j hij
    refine Set.disjoint_left.2 fun z hi hj => ?_
    exact Set.disjoint_left.1 (cells_disjoint T hij) hi.1 hj.1
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ((cells_cover T).symm ▸ Set.mem_univ z.1 :
      z.1 ∈ ⋃ i, T.A i ×ˢ T.B i)
    exact Set.mem_iUnion.2 ⟨k, hk, Set.mem_univ _⟩

lemma PP_restrict_map (i : Fin T.m) :
    ((PP D).restrict (Scell D i)).map (Psi D) =
      (Gam n).restrict ((T.A i ×ˢ T.B i) ×ˢ Set.univ) := by
  ext U hU
  rw [Measure.map_apply (measurable_Psi D) hU, Measure.restrict_apply (measurable_Psi D hU),
    Measure.restrict_apply hU, Set.inter_comm, PP_cell D i U hU, Set.inter_comm]

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt FluctAux

/-! ### Moments of Gaussian polynomials -/

lemma amr_gauss_coord (n : ℕ) (i : Fin n) : AMr (gaussVec n) (fun Z => Z i) := by
  intro k
  exact IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj i) k (ENNReal.natCast_ne_top k)

lemma am_bilin2 {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g1 g2 : α → Mat n} {u w : α → Fin n → ℂ}
    (hg1 : ∀ a b, AMr μ (fun x => g1 x a b)) (hg2 : ∀ a b, AMr μ (fun x => g2 x a b))
    (hu : ∀ i, AM μ (fun x => u x i)) (hw : ∀ i, AM μ (fun x => w x i)) :
    AM μ (fun x => bilin (cMat (g1 x) (g2 x)) (u x) (w x)) := by
  simp only [bilin, cMat]
  refine am_sum _ fun i => am_sum _ fun j => ?_
  exact am_mul (am_mul (hu i) (am_add (am_ofReal (hg1 i j))
    (am_mul (am_const I) (am_ofReal (hg2 i j))))) (hw j)

/-- `Q = ½ wᵀ (G + iG') w` with `w = Y + iZ`, as a function of `((Y, G), (Z, G'))`. -/
noncomputable def Qf (n : ℕ) (w : (Vec n × Mat n) × (Vec n × Mat n)) : ℂ :=
  bilin (cMat w.1.2 w.2.2) (cplx w.1.1 w.2.1) (cplx w.1.1 w.2.1) / 2

lemma measurable_Qf (n : ℕ) : Measurable (Qf n) := by
  unfold Qf bilin cMat cplx; fun_prop

lemma am_Qf (n : ℕ) : AM (Gam n) (Qf n) := by
  unfold Qf Gam
  have hYG : MeasurePreserving (fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.1)
      ((gaussPair n).prod ((gaussVec n).prod (goe n))) (gaussPair n) := measurePreserving_fst
  have hZG : MeasurePreserving (fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.2)
      ((gaussPair n).prod ((gaussVec n).prod (goe n))) ((gaussVec n).prod (goe n)) :=
    measurePreserving_snd
  have hY : MeasurePreserving (fun p : Vec n × Mat n => p.1) (gaussPair n) (gaussVec n) := by
    unfold gaussPair; exact measurePreserving_fst
  have hG : MeasurePreserving (fun p : Vec n × Mat n => p.2) (gaussPair n) (goe n) := by
    unfold gaussPair; exact measurePreserving_snd
  have hZ : MeasurePreserving (fun p : Vec n × Mat n => p.1) ((gaussVec n).prod (goe n))
      (gaussVec n) := measurePreserving_fst
  have hG' : MeasurePreserving (fun p : Vec n × Mat n => p.2) ((gaussVec n).prod (goe n))
      (goe n) := measurePreserving_snd
  have hdiv : ∀ f : (Vec n × Mat n) × (Vec n × Mat n) → ℂ, AM ((gaussPair n).prod
      ((gaussVec n).prod (goe n))) f → AM ((gaussPair n).prod ((gaussVec n).prod (goe n)))
        (fun w => f w / 2) := by
    intro f hf
    simpa [div_eq_mul_inv, mul_comm] using am_mul (am_const (2 : ℂ)⁻¹) hf
  refine hdiv _ (am_bilin2 ?_ ?_ ?_ ?_)
  · intro a b; exact amr_comp (hG.comp hYG) (amr_goe a b)
  · intro a b; exact amr_comp (hG'.comp hZG) (amr_goe a b)
  · intro i
    exact am_cplx (a := fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.1.1)
      (b := fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.2.1)
      (fun i => amr_comp (f := fun Z : Vec n => Z i) (hY.comp hYG) (amr_gauss_coord n i))
      (fun i => amr_comp (f := fun Z : Vec n => Z i) (hZ.comp hZG) (amr_gauss_coord n i)) i
  · intro i
    exact am_cplx (a := fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.1.1)
      (b := fun w : (Vec n × Mat n) × (Vec n × Mat n) => w.2.1)
      (fun i => amr_comp (f := fun Z : Vec n => Z i) (hY.comp hYG) (amr_gauss_coord n i))
      (fun i => amr_comp (f := fun Z : Vec n => Z i) (hZ.comp hZG) (amr_gauss_coord n i)) i

lemma integral_Qf_pow (n : ℕ) (Y : Vec n) (G : Mat n) (j : ℕ) (hj : 1 ≤ j) :
    ∫ r, Qf n ((Y, G), r) ^ j ∂((gaussVec n).prod (goe n)) = Fk j n Y G / 2 ^ j := by
  rw [(lemma_2_2 n j hj).1 Y G]
  unfold Qf
  simp_rw [div_pow]
  rw [integral_div]

lemma integrable_of_am {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AM μ f) : Integrable f μ := by
  have h1 : MemLp f 1 μ := by simpa using hf 1
  exact memLp_one_iff_integrable.1 h1

lemma integral_Qf_pow_zero (n k : ℕ) (hk : 1 ≤ k) :
    ∫ w, Qf n w ^ (2 * k) ∂(Gam n) = 0 := by
  have hint : Integrable (fun w => Qf n w ^ (2 * k)) (Gam n) :=
    integrable_of_am (am_pow (am_Qf n) _)
  unfold Gam at hint ⊢
  rw [integral_prod _ hint]
  have h2 : ∀ p : Vec n × Mat n, ∫ r, Qf n (p, r) ^ (2 * k) ∂((gaussVec n).prod (goe n)) =
      Fk (2 * k) n p.1 p.2 / 2 ^ (2 * k) := fun p => integral_Qf_pow n p.1 p.2 _ (by omega)
  simp_rw [h2]
  rw [integral_div, (lemma_2_2 n (2 * k) (by omega)).2.2.2.2.2.2]
  simp

/-! ### The random variables on the big space -/

variable {n d : ℕ} {T : RectPartition (Vec n) (Mat n) d} (D : Dec T)

noncomputable def QQ (z : XT D × RT n) : ℂ := Qf n (Psi D z)

lemma measurable_QQ : Measurable (QQ D) := (measurable_Qf n).comp (measurable_Psi D)

lemma am_QQ : AM (PP D) (QQ D) := by
  intro j
  have h := am_Qf n j
  rw [← PP_map D] at h
  exact (memLp_map_measure_iff (measurable_Qf n).aestronglyMeasurable
    (measurable_Psi D).aemeasurable).1 h

lemma integral_QQ_pow_zero (k : ℕ) (hk : 1 ≤ k) : ∫ z, QQ D z ^ (2 * k) ∂(PP D) = 0 := by
  have h := integral_Qf_pow_zero n k hk
  rw [← PP_map D, integral_map (measurable_Psi D).aemeasurable
    ((measurable_Qf n).pow_const _).aestronglyMeasurable] at h
  exact h

lemma cellIntegral_eq (k : ℕ) (hk : 1 ≤ k) (i : Fin T.m) :
    cellIntegral k n T i = 2 ^ k * ∫ z in Scell D i, QQ D z ^ k ∂(PP D) := by
  have h1 : ∫ z in Scell D i, QQ D z ^ k ∂(PP D) =
      ∫ w in (T.A i ×ˢ T.B i) ×ˢ Set.univ, Qf n w ^ k ∂(Gam n) := by
    rw [← PP_restrict_map D i, integral_map (measurable_Psi D).aemeasurable
      ((measurable_Qf n).pow_const _).aestronglyMeasurable]
    rfl
  have hint : Integrable (fun w => Qf n w ^ k) (Gam n) := integrable_of_am (am_pow (am_Qf n) _)
  rw [h1]
  unfold Gam at hint ⊢
  rw [setIntegral_prod _ hint.integrableOn, Measure.restrict_univ]
  have h2 : ∀ p : Vec n × Mat n, ∫ r, Qf n (p, r) ^ k ∂((gaussVec n).prod (goe n)) =
      Fk k n p.1 p.2 / 2 ^ k := fun p => integral_Qf_pow n p.1 p.2 _ hk
  simp_rw [h2]
  rw [integral_div, cellIntegral]
  field_simp

/-! ### The conditioning σ-algebra, the center and the conditional moments -/

/-- The σ-algebra generated by `(ω⃗, i, G)`. -/
abbrev mF : MeasurableSpace (XT D × RT n) :=
  MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (XT D))

lemma mF_le : mF D ≤ (inferInstance : MeasurableSpace (XT D × RT n)) := measurable_fst.comap_le

/-- The conditional mean of `Q` given `(ω⃗, i, G)`, as a function of `x`. -/
noncomputable def meanQ (x : XT D) : ℂ := ∫ r, QQ D (x, r) ∂(kap D x)

lemma stronglyMeasurable_meanQ : StronglyMeasurable (meanQ D) :=
  (measurable_QQ D).stronglyMeasurable.integral_kernel_prod_right'

/-- The real center `α' = Re 𝔼[Q | ω⃗, i, G]`. -/
noncomputable def alpha (z : XT D × RT n) : ℝ := (meanQ D z.1).re

lemma alpha_sm : StronglyMeasurable[mF D] (alpha D) := by
  have h : StronglyMeasurable (fun x => (meanQ D x).re) :=
    (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_meanQ D))
  exact h.comp_measurable (comap_measurable Prod.fst)

lemma measurable_alpha : Measurable (alpha D) :=
  ((stronglyMeasurable_meanQ D).measurable.re).comp measurable_fst

lemma meanQ_ae : (fun z : XT D × RT n => meanQ D z.1) =ᵐ[PP D] (PP D)[QQ D | mF D] := by
  unfold PP
  exact condExp_compProd_fst (muX D) (kap D) (integrable_of_am (am_QQ D))
    (measurable_QQ D).stronglyMeasurable

lemma amr_alpha : AMr (PP D) (alpha D) := by
  intro j
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simpa [memLp_zero_iff_aestronglyMeasurable] using
      (measurable_alpha D).aestronglyMeasurable
  · have h1 : MemLp ((PP D)[QQ D | mF D]) j (PP D) :=
      (am_QQ D j).condExp (by exact_mod_cast hj)
    have h2 : MemLp (fun z : XT D × RT n => meanQ D z.1) j (PP D) := h1.ae_eq (meanQ_ae D).symm
    exact h2.re

/-- The conditional centred moment `K_l(x) = 𝔼[(Q - α')^l | x]`. -/
noncomputable def Kl (l : ℕ) (x : XT D) : ℂ :=
  ∫ r, (QQ D (x, r) - ((meanQ D x).re : ℂ)) ^ l ∂(kap D x)

lemma measurable_Kl (l : ℕ) : Measurable (Kl D l) := by
  have h : StronglyMeasurable (fun z : XT D × RT n => (QQ D z - (alpha D z : ℂ)) ^ l) :=
    (((measurable_QQ D).sub (measurable_alpha D).complex_ofReal).pow_const l).stronglyMeasurable
  exact h.integral_kernel_prod_right'.measurable

lemma condExp_Kl (l : ℕ) :
    (PP D)[fun z => (QQ D z - (alpha D z : ℂ)) ^ l | mF D] =ᵐ[PP D] fun z => Kl D l z.1 := by
  have hAM : AM (PP D) (fun z => (QQ D z - (alpha D z : ℂ)) ^ l) :=
    am_pow (am_sub (am_QQ D) (am_ofReal (amr_alpha D))) l
  unfold PP at hAM ⊢
  refine (condExp_compProd_fst (muX D) (kap D) (integrable_of_am hAM)
    (((measurable_QQ D).sub (measurable_alpha D).complex_ofReal).pow_const l).stronglyMeasurable).symm
    |>.trans ?_
  exact Filter.Eventually.of_forall fun z => rfl

lemma eLpNorm_condExp_Kl (l : ℕ) (p : ℝ≥0∞) :
    eLpNorm ((PP D)[fun z => (QQ D z - (alpha D z : ℂ)) ^ l | mF D]) p (PP D) =
      eLpNorm (Kl D l) p (muX D) := by
  rw [eLpNorm_congr_ae (condExp_Kl D l)]
  have hmp : MeasurePreserving (Prod.fst : XT D × RT n → XT D) (PP D) (muX D) :=
    ⟨measurable_fst, by unfold PP; rw [← Measure.fst]; exact Measure.fst_compProd (muX D) (kap D)⟩
  have h := eLpNorm_comp_measurePreserving (p := p) (measurable_Kl D l).aestronglyMeasurable hmp
  exact h

/-- `∑_i |cellIntegral_i| ≤ 2^k ‖𝔼[Q^k | 𝓕]‖_2`. -/
lemma sum_cell_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ i, ‖cellIntegral k n T i‖ₑ ≤
      2 ^ k * eLpNorm ((PP D)[fun z => QQ D z ^ k | mF D]) 2 (PP D) := by
  set g := (PP D)[fun z => QQ D z ^ k | mF D] with hg
  have hint : Integrable (fun z => QQ D z ^ k) (PP D) := integrable_of_am (am_pow (am_QQ D) k)
  have hmS : ∀ i, MeasurableSet[mF D] (Scell D i) := by
    intro i
    exact ⟨{x : XT D | x.2.1 = i}, (measurable_fst.comp measurable_snd) (measurableSet_singleton i),
      rfl⟩
  have h1 : ∀ i, ‖cellIntegral k n T i‖ₑ ≤ 2 ^ k * ∫⁻ z in Scell D i, ‖g z‖ₑ ∂(PP D) := by
    intro i
    rw [cellIntegral_eq D k hk i, ← setIntegral_condExp (mF_le D) hint (hmS i), enorm_mul]
    gcongr
    · have h2 : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; simp
      rw [enorm_pow, h2]
    · exact enorm_integral_le_lintegral_enorm _
  calc ∑ i, ‖cellIntegral k n T i‖ₑ ≤ ∑ i, 2 ^ k * ∫⁻ z in Scell D i, ‖g z‖ₑ ∂(PP D) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 ^ k * ∫⁻ z, ‖g z‖ₑ ∂(PP D) := by
        rw [← Finset.mul_sum, ← lintegral_partition (PP D) (Scell D) (measurableSet_Scell D)
          (Scell_disjoint D) (Scell_cover D)]
    _ = 2 ^ k * eLpNorm g 1 (PP D) := by rw [eLpNorm_one_eq_lintegral_enorm]
    _ ≤ 2 ^ k * eLpNorm g 2 (PP D) := by
        gcongr
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
          ((stronglyMeasurable_condExp (m := mF D)).mono (mF_le D)).aestronglyMeasurable

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt

lemma k3_lintegral_eq_eLpNorm_pow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (r : ℝ) (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- Change of density from `μ` to `μ|_B` (Hölder with exponent `p = 2k + log(1/μ(B))`). -/
lemma change_density {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℂ) (hf : AEStronglyMeasurable f μ) (B : Set α) (_hB : MeasurableSet B)
    (k l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ 2 * k) (L : ℝ) (hL : 0 ≤ L)
    (h : eLpNorm f (ENNReal.ofReal ((2 * k + Real.log (1 / (μ B).toReal)) / l)) μ ≤
      ENNReal.ofReal (L ^ l)) :
    ∫⁻ x in B, ‖f x‖ₑ ^ ((2 * k : ℝ) / l) ∂μ ≤
      ENNReal.ofReal ((L * Real.exp 1) ^ (2 * k)) * μ B := by
  by_cases hB0 : μ B = 0
  · rw [Measure.restrict_eq_zero.mpr hB0]; simp
  set t := (μ B).toReal with ht
  have htpos : 0 < t := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  have ht1 : t ≤ 1 := by
    rw [ht]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hμB : μ B = ENNReal.ofReal t := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  set b := Real.log (1 / t) with hb
  have hb0 : 0 ≤ b := Real.log_nonneg (by rw [le_div_iff₀ htpos]; linarith)
  have hlogt : Real.log t = -b := by rw [hb, one_div, Real.log_inv]; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hk0 : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ 2 * k := by exact_mod_cast hl.trans hlk
    linarith
  have hlk' : (l : ℝ) ≤ 2 * k := by exact_mod_cast hlk
  set p := 2 * (k : ℝ) + b with hp
  have hp0 : 0 < p := by linarith
  set r := (2 * k : ℝ) / l with hr
  set q := p / l with hq
  have hr0 : 0 < r := div_pos hk0 hl0
  have hrq : r ≤ q := div_le_div_of_nonneg_right (by linarith) hl0.le
  -- Hölder on `μ|_B`
  have hH : eLpNorm f (ENNReal.ofReal r) (μ.restrict B) ≤
      ENNReal.ofReal (L ^ l) * ENNReal.ofReal (t ^ (1 / r - 1 / q)) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hrq)
      hf.restrict (μ := μ.restrict B)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr0.le,
      ENNReal.toReal_ofReal (hr0.le.trans hrq), hμB, ENNReal.ofReal_rpow_of_pos htpos] at h1
    refine h1.trans ?_
    gcongr
    exact (eLpNorm_mono_measure f Measure.restrict_le_self).trans h
  rw [k3_lintegral_eq_eLpNorm_pow _ f r hr0]
  calc eLpNorm f (ENNReal.ofReal r) (μ.restrict B) ^ r
      ≤ (ENNReal.ofReal (L ^ l) * ENNReal.ofReal (t ^ (1 / r - 1 / q))) ^ r :=
        ENNReal.rpow_le_rpow hH hr0.le
    _ = ENNReal.ofReal ((L ^ l * t ^ (1 / r - 1 / q)) ^ r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hr0.le]
    _ ≤ ENNReal.ofReal ((L * Real.exp 1) ^ (2 * k) * t) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hL, ← Real.rpow_mul htpos.le]
        have e1 : (l : ℝ) * r = ((2 * k : ℕ) : ℝ) := by
          rw [hr]; push_cast; field_simp
        have hkne : (k : ℝ) ≠ 0 := by intro h0; rw [h0] at hk0; simp at hk0
        have e2 : (1 / r - 1 / q) * r = 1 - 2 * k / p := by
          rw [hr, hq]; field_simp
        rw [e1, e2, Real.rpow_natCast, mul_pow]
        have e3 : t ^ (1 - 2 * (k : ℝ) / p) = t * Real.exp (b * (2 * k) / p) := by
          rw [Real.rpow_sub htpos, Real.rpow_one, Real.rpow_def_of_pos htpos, hlogt, div_eq_mul_inv,
            ← Real.exp_neg]
          congr 1; ring_nf
        rw [e3]
        have e4 : Real.exp (b * (2 * k) / p) ≤ Real.exp 1 ^ (2 * k) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ hp0]; push_cast
          nlinarith
        have hLp : 0 ≤ L ^ (2 * k) := by positivity
        calc L ^ (2 * k) * (t * Real.exp (b * (2 * k) / p))
            ≤ L ^ (2 * k) * (t * Real.exp 1 ^ (2 * k)) := by gcongr
          _ = L ^ (2 * k) * Real.exp 1 ^ (2 * k) * t := by ring
    _ = ENNReal.ofReal ((L * Real.exp 1) ^ (2 * k)) * μ B := by
        rw [hμB, ENNReal.ofReal_mul (by positivity)]

/-- Minkowski for the component parameter. -/
lemma lintegral_c_pow {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    (c : Ω → ℝ) (hc : Measurable c) (hc0 : ∀ ω, 0 ≤ c ω) (k : ℕ) (hk : 1 ≤ k) (A K : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (h : eLpNorm c (ENNReal.ofReal (2 * k)) π ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal (c ω + K) ^ (2 * k) ∂π ≤ ENNReal.ofReal (A + K) ^ (2 * k) := by
  have hk0 : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have h1 : ∀ ω, ENNReal.ofReal (c ω + K) ^ (2 * k) = ‖c ω + K‖ₑ ^ (2 * (k : ℝ)) := by
    intro ω
    rw [Real.enorm_eq_ofReal (by linarith [hc0 ω]), ← hcast, ENNReal.rpow_natCast]
  simp_rw [h1]
  rw [k3_lintegral_eq_eLpNorm_pow π (fun ω => c ω + K) _ hk0]
  have h2 : eLpNorm (fun ω => c ω + K) (ENNReal.ofReal (2 * k)) π ≤ ENNReal.ofReal (A + K) := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * k) := by
      rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc eLpNorm (fun ω => c ω + K) (ENNReal.ofReal (2 * k)) π
        ≤ eLpNorm c (ENNReal.ofReal (2 * k)) π +
            eLpNorm (fun _ => K) (ENNReal.ofReal (2 * k)) π :=
          eLpNorm_add_le hc.aestronglyMeasurable aestronglyMeasurable_const hp1
      _ ≤ ENNReal.ofReal A + ENNReal.ofReal K := by
          gcongr
          rw [eLpNorm_const _ (by simp; omega) (NeZero.ne π)]
          simp [Real.enorm_eq_ofReal hK]
      _ = ENNReal.ofReal (A + K) := (ENNReal.ofReal_add hA hK).symm
  calc eLpNorm (fun ω => c ω + K) (ENNReal.ofReal (2 * k)) π ^ (2 * (k : ℝ))
      ≤ ENNReal.ofReal (A + K) ^ (2 * (k : ℝ)) := ENNReal.rpow_le_rpow h2 hk0.le
    _ = ENNReal.ofReal (A + K) ^ (2 * k) := by rw [← hcast, ENNReal.rpow_natCast]

lemma k3_cellOf_eq {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d) (i : Fin T.m)
    (p : Vec n × Mat n) (hp : p ∈ T.A i ×ˢ T.B i) : cellOf T p = i := by
  unfold cellOf
  exact (T.existsUnique p.1 p.2).unique (T.existsUnique p.1 p.2).exists.choose_spec ⟨hp.1, hp.2⟩

/-- Surprise moments (Lemma 2.1) summed over the cells. -/
lemma sum_surprise {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d) (k : ℕ) (hk : 1 ≤ k) (u : ℝ)
    (hu : 0 ≤ u) :
    ∑ i, gaussVec n (T.A i) * goe n (T.B i) *
      ENNReal.ofReal (Real.log (1 / (gaussVec n (T.A i)).toReal) +
        Real.log (1 / (goe n (T.B i)).toReal) + u) ^ (2 * k) ≤
      ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + 2 * k) ^ (2 * k) := by
  have hk1 : (1 : ℝ) ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < 2 * k := by linarith
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hL := (lemma_2_1 n d T).2 u (2 * k) hu hk1
  have hcell : ∀ i, gaussVec n (T.A i) * goe n (T.B i) *
      ENNReal.ofReal (Real.log (1 / (gaussVec n (T.A i)).toReal) +
        Real.log (1 / (goe n (T.B i)).toReal) + u) ^ (2 * k) =
      ∫⁻ p in T.A i ×ˢ T.B i, ENNReal.ofReal (surprise n T p + u) ^ (2 * k) ∂(gaussPair n) := by
    intro i
    rw [setLIntegral_congr_fun (cells_meas T i) (g := fun _ =>
      ENNReal.ofReal (Real.log (1 / (gaussVec n (T.A i)).toReal) +
        Real.log (1 / (goe n (T.B i)).toReal) + u) ^ (2 * k))]
    · rw [setLIntegral_const, gaussPair_cell, mul_comm]
    · intro p hp
      simp only [surprise, k3_cellOf_eq T i p hp]
  simp_rw [hcell]
  rw [← lintegral_partition (gaussPair n) (fun i => T.A i ×ˢ T.B i) (cells_meas T)
    (cells_disjoint T) (cells_cover T)]
  calc ∫⁻ p, ENNReal.ofReal (surprise n T p + u) ^ (2 * k) ∂(gaussPair n)
      ≤ ∫⁻ p, ‖surprise n T p + u‖ₑ ^ (2 * (k : ℝ)) ∂(gaussPair n) := by
        refine lintegral_mono fun p => ?_
        rw [← hcast, ENNReal.rpow_natCast]
        gcongr
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = eLpNorm (fun p => surprise n T p + u) (ENNReal.ofReal (2 * k)) (gaussPair n) ^
          (2 * (k : ℝ)) := k3_lintegral_eq_eLpNorm_pow _ (fun p => surprise n T p + u) _ hk0
    _ ≤ ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + 2 * k) ^ (2 * (k : ℝ)) :=
        ENNReal.rpow_le_rpow hL hk0.le
    _ = ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + 2 * k) ^ (2 * k) := by
        rw [← hcast, ENNReal.rpow_natCast]

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt

lemma d52_cell {n : ℕ} (A : Set (Vec n)) (hA : MeasurableSet A) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (π : Measure Ω') (E : Ω' → Submodule ℝ (Vec n))
      (y : Ω' → Vec n) (φ : Ω' → Vec n → ℝ) (σ : Ω' → ℝ),
      IsProbabilityMeasure π ∧
      (∀ ω, y ω ∈ E ω ∧ IsSGDensityOn (E ω)ᗮ (φ ω) (σ ω) 5) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        Measurable (fun ω => componentLaw (E ω) (y ω) (φ ω) S)) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        gaussVec n (A ∩ S) = gaussVec n A * ∫⁻ ω, componentLaw (E ω) (y ω) (φ ω) S ∂π) ∧
      Measurable (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) ∧
      (∀ u : ℝ, 1 ≤ u →
        eLpNorm (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) (ENNReal.ofReal u) π ≤
          ENNReal.ofReal (4 * Real.log (1 / (gaussVec n A).toReal) + 8 * u)) := by
  by_cases h0 : gaussVec n A = 0
  · have ha : Real.log (1 / (gaussVec n A).toReal) = 0 := by simp [h0]
    obtain ⟨Ω', mΩ, π, E, y, φ, σ, hπ, hcomp, hmeas, _, hmC, _, _, hLp⟩ :=
      theorem_5_2 n (fun _ => 1) 0 measurable_const (fun _ => zero_le_one)
        (by simp) (Filter.Eventually.of_forall fun _ => by simp)
    refine ⟨Ω', mΩ, π, E, y, φ, σ, hπ, hcomp, hmeas, ?_, hmC, ?_⟩
    · intro S _
      rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    · intro u hu; rw [ha]; exact hLp u hu
  · set t := (gaussVec n A).toReal with ht
    have htop : gaussVec n A ≠ ∞ := measure_ne_top _ _
    have ht0 : 0 < t := ENNReal.toReal_pos h0 htop
    set ρ : Vec n → ℝ := A.indicator (fun _ => 1 / t) with hρ
    have hρm : Measurable ρ := measurable_const.indicator hA
    have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
    have hρ1 : ∫ x, ρ x ∂(gaussVec n) = 1 := by
      rw [hρ, integral_indicator_const _ hA, smul_eq_mul, measureReal_def, ← ht]
      field_simp
    have hρa : ∀ᵐ x ∂(gaussVec n), ρ x ≤ Real.exp (Real.log (1 / t)) := by
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.exp_log (by positivity)]
      by_cases hx : x ∈ A
      · simp [hρ, hx]
      · simp [hρ, hx]; positivity
    obtain ⟨Ω', mΩ, π, E, y, φ, σ, hπ, hcomp, hmeas, hdec, hmC, _, _, hLp⟩ :=
      theorem_5_2 n ρ (Real.log (1 / t)) hρm hρ0 hρ1 hρa
    refine ⟨Ω', mΩ, π, E, y, φ, σ, hπ, hcomp, hmeas, ?_, hmC, hLp⟩
    intro S hS
    have h1 := hdec S hS
    rw [withDensity_apply _ hS] at h1
    have h2 : ∫⁻ x in S, ENNReal.ofReal (ρ x) ∂(gaussVec n) =
        ENNReal.ofReal (1 / t) * gaussVec n (A ∩ S) := by
      have h3 : (fun x => ENNReal.ofReal (ρ x)) = A.indicator (fun _ => ENNReal.ofReal (1 / t)) := by
        funext x
        by_cases hx : x ∈ A
        · simp [hρ, hx]
        · simp [hρ, hx]
      rw [h3, lintegral_indicator hA, setLIntegral_const, Measure.restrict_apply hA]
    rw [h2] at h1
    rw [← h1, ← mul_assoc]
    have h4 : gaussVec n A * ENNReal.ofReal (1 / t) = 1 := by
      rw [← ENNReal.ofReal_toReal htop, ← ht, ← ENNReal.ofReal_mul ht0.le, mul_one_div_cancel ht0.ne',
        ENNReal.ofReal_one]
    rw [h4, one_mul]

lemma exists_dec {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d) : Nonempty (Dec T) := by
  have h := fun i => d52_cell (T.A i) (T.measurableSet_A i)
  choose Ω' mΩ π E y φ σ hπ hcomp hmeas hdec hmC hLp using h
  exact ⟨⟨Ω', mΩ, π, E, y, φ, σ, hπ, hcomp, hmeas, hdec, hmC, hLp⟩⟩

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt FluctAux

/-- The integrand `Q = ½ wᵀ (G + iG') w` with `G` frozen, `q = (Y, Z, G')`. -/
noncomputable def k1F {n : ℕ} (G : Mat n) (q : Vec n × (Vec n × Mat n)) : ℂ :=
  bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2

/-- The per-component centred moments `m_s(G)` of (B). -/
noncomputable def k1m {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (s : ℕ)
    (G : Mat n) : ℂ :=
  ∫ q, (k1F G q - (center E y G : ℂ)) ^ s ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))

lemma k1_probComp {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) : IsProbabilityMeasure (componentLaw E y φ) := by
  have := CompBoundAux.isProb_bulkLaw _ _ _ _ hφ
  unfold componentLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma k1_am {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) (G : Mat n) :
    AM ((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) (k1F G) := by
  have := CompBoundAux.isProb_bulkLaw _ _ _ _ hφ
  have := k1_probComp E y φ σ B hφ
  have h1 : MeasurePreserving (fun q : Vec n × (Vec n × Mat n) => q.1)
      ((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) (componentLaw E y φ) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (fun q : Vec n × (Vec n × Mat n) => q.2)
      ((componentLaw E y φ).prod ((gaussVec n).prod (goe n))) ((gaussVec n).prod (goe n)) :=
    measurePreserving_snd
  have hZ : MeasurePreserving (fun p : Vec n × Mat n => p.1) ((gaussVec n).prod (goe n))
      (gaussVec n) := measurePreserving_fst
  have hG' : MeasurePreserving (fun p : Vec n × Mat n => p.2) ((gaussVec n).prod (goe n))
      (goe n) := measurePreserving_snd
  have hY : ∀ j, AMr (componentLaw E y φ) (fun x => x j) := by
    intro j k
    unfold componentLaw
    rw [memLp_map_measure_iff (by fun_prop : Measurable fun x : Vec n => x j).aestronglyMeasurable
      (by fun_prop : Measurable fun z : Vec n => y + z).aemeasurable]
    have := (memLp_const (μ := bulkLawOn Eᗮ φ) (p := (k : ℝ≥0∞)) (y j)).add
      (amr_bulk E φ σ B hφ j k)
    convert this using 1
    ext z; simp
  have hg : ∀ a b, AMr ((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))
      (fun q => q.2.2 a b) := fun a b =>
    amr_comp (f := fun M : Mat n => M a b) (hG'.comp h2) (amr_goe a b)
  have hu : ∀ j, AM ((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))
      (fun q : Vec n × (Vec n × Mat n) => cplx q.1 q.2.1 j) := fun j =>
    am_cplx (a := fun q : Vec n × (Vec n × Mat n) => q.1)
      (b := fun q : Vec n × (Vec n × Mat n) => q.2.1)
      (fun j => amr_comp (f := fun x : Vec n => x j) h1 (hY j))
      (fun j => amr_comp (f := fun x : Vec n => x j) (hZ.comp h2) (amr_gauss_coord n j)) j
  have hb := am_bilin G (g := fun q : Vec n × (Vec n × Mat n) => q.2.2)
    (u := fun q : Vec n × (Vec n × Mat n) => cplx q.1 q.2.1)
    (w := fun q : Vec n × (Vec n × Mat n) => cplx q.1 q.2.1) hg hu hu
  have := am_mul (am_const (μ := (componentLaw E y φ).prod ((gaussVec n).prod (goe n)))
    (2 : ℂ)⁻¹) hb
  unfold k1F
  simpa [div_eq_mul_inv, mul_comm] using this

lemma k1_meas {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ B : ℝ)
    (hφ : IsSGDensityOn Eᗮ φ σ B) (s : ℕ) : Measurable (k1m E y φ s) := by
  have := k1_probComp E y φ σ B hφ
  have hc : Continuous (fun pq : Mat n × (Vec n × (Vec n × Mat n)) =>
      (k1F pq.1 pq.2 - (center E y pq.1 : ℂ)) ^ s) := by
    unfold k1F center bilin cMat cplx; fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right'
    (ν := (componentLaw E y φ).prod ((gaussVec n).prod (goe n)))).measurable

lemma k1_term (a δ : ℂ) (s l : ℕ) (h0 : s = 0 → a = 1) :
    ‖a * (-((δ.re : ℝ) : ℂ)) ^ (l - s) * (l.choose s : ℂ)‖ₑ ≤
      (l.choose s : ℝ≥0∞) * (‖δ‖ₑ ^ (l - s) * (if s = 0 then 1 else ‖a‖ₑ)) := by
  have hc : ‖(l.choose s : ℂ)‖ₑ = (l.choose s : ℝ≥0∞) := by
    rw [← ofReal_norm]; simp
  have hd : ‖-((δ.re : ℝ) : ℂ)‖ₑ ≤ ‖δ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm δ
  rw [enorm_mul, enorm_mul, enorm_pow, hc]
  by_cases hs : s = 0
  · rw [h0 hs, if_pos hs, enorm_one, one_mul, mul_one, mul_comm]
    gcongr
  · rw [if_neg hs]
    calc ‖a‖ₑ * ‖-((δ.re : ℝ) : ℂ)‖ₑ ^ (l - s) * (l.choose s : ℝ≥0∞)
        = (l.choose s : ℝ≥0∞) * (‖-((δ.re : ℝ) : ℂ)‖ₑ ^ (l - s) * ‖a‖ₑ) := by
          rw [mul_comm ‖a‖ₑ, mul_comm _ (l.choose s : ℝ≥0∞)]
      _ ≤ _ := by gcongr

lemma k1_main {n : ℕ} (C : ℝ) (hC : 0 < C)
    (hB : ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ),
      y ∈ E → IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (fun G : Mat n =>
            ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
                (center E y G : ℂ)) ^ l
              ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))))
          (ENNReal.ofReal (p / l)) (goe n) ≤
          ENNReal.ofReal ((C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l))
    (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ) (hy : y ∈ E)
    (hφ : IsSGDensityOn Eᗮ φ σ 5) (k l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ 2 * k) (p : ℝ)
    (hp : 2 * (k : ℝ) ≤ p) (K : Mat n → ℂ)
    (hK : ∀ G, K G = ∫ r, (k1F G r - (((∫ r', k1F G r'
        ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))).re : ℝ) : ℂ)) ^ l
        ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n)))) :
    eLpNorm K (ENNReal.ofReal (p / l)) (goe n) ≤
      ENNReal.ofReal ((2 * C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l) := by
  have := k1_probComp E y φ σ 5 hφ
  set ν := (componentLaw E y φ).prod ((gaussVec n).prod (goe n)) with hν
  set X := σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p with hX
  have hσ : 0 ≤ σ := CompBoundAux.sigma_nonneg _ _ _ _ hφ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlr : (l : ℝ) ≤ 2 * k := by exact_mod_cast hlk
  have hlp : (l : ℝ) ≤ p := le_trans hlr hp
  have hp0 : 0 < p := lt_of_lt_of_le hl0 hlp
  have hX0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ ‖y‖ ^ 2 := by positivity
    have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by positivity
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    rw [hX]; linarith
  have hm0 : ∀ G, k1m E y φ 0 G = 1 := by
    intro G; simp [k1m]
  -- the moment bounds from (B)
  have hBs : ∀ s, 1 ≤ s → s ≤ l →
      eLpNorm (k1m E y φ s) (ENNReal.ofReal (p / s)) (goe n) ≤
        ENNReal.ofReal (C * l * X) ^ s := by
    intro s hs1 hsl
    have h := hB n E y φ σ hy hφ k s hs1 (le_trans hsl hlk) p hp
    refine le_trans h ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ s)
    have : (s : ℝ) ≤ l := by exact_mod_cast hsl
    gcongr
  have hu : eLpNorm (fun G => ‖k1m E y φ 1 G‖ₑ) (ENNReal.ofReal p) (goe n) ≤
      ENNReal.ofReal (C * l * X) := by
    rw [eLpNorm_enorm]
    simpa using hBs 1 le_rfl hl
  -- pointwise bound
  have hpt : ∀ G, ‖K G‖ₑ ≤ ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ≥0∞) *
      (‖k1m E y φ 1 G‖ₑ ^ (l - s) * (if s = 0 then 1 else ‖k1m E y φ s G‖ₑ)) := by
    intro G
    have hδ : (∫ r, (k1F G r - (center E y G : ℂ)) ∂ν) = k1m E y φ 1 G := by
      simp [k1m, hν]
    rw [hK G, binom_center ν (k1F G) (k1_am E y φ σ 5 hφ G) (center E y G) l, hδ]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    exact k1_term (k1m E y φ s G) (k1m E y φ 1 G) s l (fun hs => by rw [hs]; exact hm0 G)
  have hmeas : ∀ s, Measurable (k1m E y φ s) := k1_meas E y φ σ 5 hφ
  have hpl : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / l) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hl0).2 hlp)
  set A := ENNReal.ofReal (C * l * X) with hA
  calc eLpNorm K (ENNReal.ofReal (p / l)) (goe n)
      ≤ eLpNorm (∑ s ∈ Finset.range (l + 1), fun G => (l.choose s : ℝ≥0∞) *
          (‖k1m E y φ 1 G‖ₑ ^ (l - s) * (if s = 0 then 1 else ‖k1m E y φ s G‖ₑ)))
          (ENNReal.ofReal (p / l)) (goe n) := by
        refine eLpNorm_mono_enorm fun G => ?_
        rw [enorm_eq_self, Finset.sum_apply]
        exact hpt G
    _ ≤ ∑ s ∈ Finset.range (l + 1), eLpNorm (fun G => (l.choose s : ℝ≥0∞) *
          (‖k1m E y φ 1 G‖ₑ ^ (l - s) * (if s = 0 then 1 else ‖k1m E y φ s G‖ₑ)))
          (ENNReal.ofReal (p / l)) (goe n) := by
        refine eLpNorm_sum_le (fun s _ => ?_) hpl
        refine Measurable.aestronglyMeasurable ?_
        refine measurable_const.mul (((hmeas 1).enorm.pow_const _).mul ?_)
        split_ifs
        · exact measurable_const
        · exact (hmeas s).enorm
    _ = ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ≥0∞) * eLpNorm (fun G =>
          ‖k1m E y φ 1 G‖ₑ ^ (l - s) * (if s = 0 then 1 else ‖k1m E y φ s G‖ₑ))
          (ENNReal.ofReal (p / l)) (goe n) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        exact CompBoundAux.eLpNorm_const_mul_enn _ _ (ENNReal.natCast_ne_top _) _ _
          (div_pos hp0 hl0)
    _ ≤ ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ≥0∞) * A ^ l := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        gcongr
        have hout := CompBoundAux.outer_term_gen (goe n) (fun G => ‖k1m E y φ 1 G‖ₑ)
          (fun G => ‖k1m E y φ s G‖ₑ) (hmeas 1).enorm l s (fun _ => (hmeas s).enorm) hl hsl p hlp
        refine hout.trans ?_
        by_cases hs0 : s = 0
        · subst hs0
          simp only [if_true, mul_one, Nat.sub_zero]
          gcongr
        · simp only [if_neg hs0]
          have hv : eLpNorm (fun G => ‖k1m E y φ s G‖ₑ) (ENNReal.ofReal (p / s)) (goe n) ≤
              A ^ s := by
            rw [eLpNorm_enorm]
            exact hBs s (Nat.one_le_iff_ne_zero.mpr hs0) hsl
          calc eLpNorm (fun G => ‖k1m E y φ 1 G‖ₑ) (ENNReal.ofReal p) (goe n) ^ (l - s) *
                eLpNorm (fun G => ‖k1m E y φ s G‖ₑ) (ENNReal.ofReal (p / s)) (goe n)
              ≤ A ^ (l - s) * A ^ s := by gcongr
            _ = A ^ l := pow_sub_mul_pow A hsl
    _ = ENNReal.ofReal ((2 * C * l * X) ^ l) := by
        rw [← Finset.sum_mul]
        have hsum : ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ≥0∞) = 2 ^ l := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; simp
        rw [hsum, hA, ← ENNReal.ofReal_pow (by positivity)]
        rw [show (2 * C * l * X) ^ l = 2 ^ l * (C * l * X) ^ l by rw [← mul_pow]; congr 1; ring,
          ENNReal.ofReal_mul (by positivity)]
        simp

variable {n d : ℕ} {T : RectPartition (Vec n) (Mat n) d} (D : Dec T)

lemma kappa_bound (C : ℝ) (hC : 0 < C)
    (hB : ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ),
      y ∈ E → IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (fun G : Mat n =>
            ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
                (center E y G : ℂ)) ^ l
              ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))))
          (ENNReal.ofReal (p / l)) (goe n) ≤
          ENNReal.ofReal ((C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l))
    (ω : ∀ i, D.Ω' i) (i : Fin T.m) (k l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ 2 * k) (p : ℝ)
    (hp : 2 * (k : ℝ) ≤ p) :
    eLpNorm (fun G : Mat n => Kl D l (ω, (i, G))) (ENNReal.ofReal (p / l)) (goe n) ≤
      ENNReal.ofReal ((2 * C * l * (D.σ i (ω i) + ‖D.y i (ω i)‖ ^ 2 +
        (Module.finrank ℝ (D.E i (ω i)) : ℝ) + (k : ℝ) ^ 2 + p)) ^ l) := by
  refine k1_main C hC hB (D.E i (ω i)) (D.y i (ω i)) (D.φ i (ω i)) (D.σ i (ω i))
    (D.comp i (ω i)).1 (D.comp i (ω i)).2 k l hl hlk p hp _ ?_
  intro G
  unfold Kl meanQ
  rw [kap_apply]
  rfl

end VSPSqrt.Thm31Aux


open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm31Aux
open VSPSqrt FluctAux

variable {n d : ℕ} {T : RectPartition (Vec n) (Mat n) d} (D : Dec T)



lemma log_inv_nonneg_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ Real.log (1 / t) := by
  rcases ht0.eq_or_lt with h | h
  · subst h; simp
  · exact Real.log_nonneg (by rw [le_div_iff₀ h]; linarith)

lemma log_inv_meas_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set α) : 0 ≤ Real.log (1 / (μ s).toReal) :=
  log_inv_nonneg_of_le_one ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ s)))

/-- The component parameter `c = σ + ‖y‖² + dim E`. -/
noncomputable def cpar (i : Fin T.m) (ω : D.Ω' i) : ℝ :=
  D.σ i ω + ‖D.y i ω‖ ^ 2 + (Module.finrank ℝ (D.E i ω) : ℝ)

lemma cpar_nonneg (i : Fin T.m) (ω : D.Ω' i) : 0 ≤ cpar D i ω := by
  have := CompBoundAux.sigma_nonneg _ _ _ _ (D.comp i ω).2
  unfold cpar; positivity

/-- Step K4: the averaged bound on `∫ |K_l|^{2k/l}`. -/
lemma Kl_lintegral_bound (C : ℝ) (hC : 0 < C)
    (hB : ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ),
      y ∈ E → IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (fun G : Mat n =>
            ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
                (center E y G : ℂ)) ^ l
              ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))))
          (ENNReal.ofReal (p / l)) (goe n) ≤
          ENNReal.ofReal ((C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l))
    (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ 2 * k) :
    ∫⁻ x, ‖Kl D l x‖ₑ ^ ((2 * k : ℝ) / l) ∂(muX D) ≤
      ENNReal.ofReal ((2 * C * l * Real.exp 1) ^ (2 * k)) * ENNReal.ofReal 4 ^ (2 * k) *
        ENNReal.ofReal ((d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k) ^ (2 * k) := by
  set r : ℝ := (2 * k : ℝ) / l with hr
  set cst : ℝ≥0∞ := ENNReal.ofReal ((2 * C * l * Real.exp 1) ^ (2 * k)) with hcst
  set u : ℝ := ((k : ℝ) ^ 2 + 18 * k) / 4 with hu
  have hu0 : 0 ≤ u := by positivity
  set a : Fin T.m → ℝ := fun i => Real.log (1 / (gaussVec n (T.A i)).toReal) with ha
  set b : Fin T.m → ℝ := fun i => Real.log (1 / (goe n (T.B i)).toReal) with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i => log_inv_meas_nonneg _ _
  have hb0 : ∀ i, 0 ≤ b i := fun i => log_inv_meas_nonneg _ _
  set K : Fin T.m → ℝ := fun i => (k : ℝ) ^ 2 + (2 * k + b i) with hK
  have hK0 : ∀ i, 0 ≤ K i := fun i => by have := hb0 i; positivity
  have hFm : Measurable (fun x : XT D => ‖Kl D l x‖ₑ ^ r) :=
    (measurable_Kl D l).enorm.pow_const r
  -- per-cell bound
  have hcell : ∀ (ω : ∀ i, D.Ω' i) (i : Fin T.m),
      ∫⁻ G in T.B i, ‖Kl D l (ω, (i, G))‖ₑ ^ r ∂(goe n) ≤
        cst * ENNReal.ofReal (cpar D i (ω i) + K i) ^ (2 * k) * goe n (T.B i) := by
    intro ω i
    have hX : 0 ≤ cpar D i (ω i) + K i := add_nonneg (cpar_nonneg D i _) (hK0 i)
    have hkb := kappa_bound D C hC hB ω i k l hl hlk (2 * k + b i) (by linarith [hb0 i])
    have hmeasG : Measurable (fun G : Mat n => Kl D l (ω, (i, G))) :=
      (measurable_Kl D l).comp (by fun_prop)
    have h1 := change_density (goe n) (fun G => Kl D l (ω, (i, G)))
      hmeasG.aestronglyMeasurable (T.B i)
      (T.measurableSet_B i) k l hl hlk (2 * C * l * (cpar D i (ω i) + K i))
      (by positivity) (by
        convert hkb using 3
        simp only [cpar, hK]; ring)
    refine h1.trans (le_of_eq ?_)
    have he : (2 * C * l * (cpar D i (ω i) + K i) * Real.exp 1) ^ (2 * k) =
        (2 * C * l * Real.exp 1) ^ (2 * k) * (cpar D i (ω i) + K i) ^ (2 * k) := by
      rw [← mul_pow]; ring
    rw [hcst, ← ENNReal.ofReal_pow hX, ← ENNReal.ofReal_mul (by positivity), he]
  -- integrate
  have step1 : ∫⁻ x, ‖Kl D l x‖ₑ ^ r ∂(muX D) =
      ∫⁻ ω, ∑ i, gaussVec n (T.A i) * ∫⁻ G in T.B i, ‖Kl D l (ω, (i, G))‖ₑ ^ r ∂(goe n)
        ∂(Measure.pi D.π) := by
    unfold muX
    rw [lintegral_prod _ hFm.aemeasurable]
    refine lintegral_congr fun ω => ?_
    exact lintegral_cellG T _ (hFm.comp measurable_prodMk_left)
  have hcm : ∀ i, Measurable (fun ω : D.Ω' i => ENNReal.ofReal (cpar D i ω + K i) ^ (2 * k)) :=
    fun i => (ENNReal.measurable_ofReal.comp ((D.measC i).add_const _)).pow_const _
  have step2 : ∫⁻ ω, ∑ i, gaussVec n (T.A i) * ∫⁻ G in T.B i, ‖Kl D l (ω, (i, G))‖ₑ ^ r ∂(goe n)
        ∂(Measure.pi D.π) ≤
      ∑ i, gaussVec n (T.A i) * goe n (T.B i) * cst *
        ∫⁻ ω, ENNReal.ofReal (cpar D i ω + K i) ^ (2 * k) ∂(D.π i) := by
    calc _ ≤ ∫⁻ ω, ∑ i, gaussVec n (T.A i) * goe n (T.B i) * cst *
          ENNReal.ofReal (cpar D i (ω i) + K i) ^ (2 * k) ∂(Measure.pi D.π) := by
          refine lintegral_mono fun ω => Finset.sum_le_sum fun i _ => ?_
          calc gaussVec n (T.A i) * ∫⁻ G in T.B i, ‖Kl D l (ω, (i, G))‖ₑ ^ r ∂(goe n)
              ≤ gaussVec n (T.A i) * (cst * ENNReal.ofReal (cpar D i (ω i) + K i) ^ (2 * k) *
                  goe n (T.B i)) := by gcongr; exact hcell ω i
            _ = _ := by ring
      _ = ∑ i, gaussVec n (T.A i) * goe n (T.B i) * cst *
          ∫⁻ ω, ENNReal.ofReal (cpar D i (ω i) + K i) ^ (2 * k) ∂(Measure.pi D.π) := by
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul]
            exact (hcm i).comp (measurable_pi_apply i)
          · intro i _
            exact ((hcm i).comp (measurable_pi_apply i)).const_mul _
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(measurePreserving_eval D.π i).lintegral_comp (hcm i)]
  have step3 : ∀ i, ∫⁻ ω, ENNReal.ofReal (cpar D i ω + K i) ^ (2 * k) ∂(D.π i) ≤
      ENNReal.ofReal 4 ^ (2 * k) * ENNReal.ofReal (a i + b i + u) ^ (2 * k) := by
    intro i
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmom := D.mom i (2 * k) (by linarith)
    have h := lintegral_c_pow (D.π i) (cpar D i) (D.measC i) (cpar_nonneg D i) k hk
      (4 * a i + 8 * (2 * k)) (K i) (by have := ha0 i; positivity) (hK0 i) hmom
    refine h.trans ?_
    rw [← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
    gcongr
    simp only [hK, hu]
    linarith [hb0 i]
  calc ∫⁻ x, ‖Kl D l x‖ₑ ^ r ∂(muX D)
      ≤ ∑ i, gaussVec n (T.A i) * goe n (T.B i) * cst *
        ∫⁻ ω, ENNReal.ofReal (cpar D i ω + K i) ^ (2 * k) ∂(D.π i) := step1 ▸ step2
    _ ≤ ∑ i, gaussVec n (T.A i) * goe n (T.B i) * cst *
        (ENNReal.ofReal 4 ^ (2 * k) * ENNReal.ofReal (a i + b i + u) ^ (2 * k)) := by
        gcongr with i; exact step3 i
    _ = cst * ENNReal.ofReal 4 ^ (2 * k) * ∑ i, gaussVec n (T.A i) * goe n (T.B i) *
        ENNReal.ofReal (a i + b i + u) ^ (2 * k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ _ := by
        gcongr
        exact sum_surprise T k hk u hu0

/-- The common hypothesis (B). -/
def HypB (C : ℝ) : Prop :=
  ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) (σ : ℝ),
      y ∈ E → IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (fun G : Mat n =>
            ∫ q, (bilin (cMat G q.2.2) (cplx q.1 q.2.1) (cplx q.1 q.2.1) / 2 -
                (center E y G : ℂ)) ^ l
              ∂((componentLaw E y φ).prod ((gaussVec n).prod (goe n))))
          (ENNReal.ofReal (p / l)) (goe n) ≤
          ENNReal.ofReal ((C * l * (σ + ‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + (k : ℝ) ^ 2 + p)) ^ l)

/-- `τ = 8 C e (d log 2 + (k² + 18k)/4 + 2k)`. -/
noncomputable def tau (C : ℝ) (d k : ℕ) : ℝ :=
  8 * C * Real.exp 1 * ((d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k)

lemma tau_nonneg (C : ℝ) (hC : 0 < C) (d k : ℕ) : 0 ≤ tau C d k := by
  unfold tau
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- Step K5: the `L^{2k/l}` bound on the conditional centred moments. -/
lemma Kl_eLpNorm_bound (C : ℝ) (hC : 0 < C) (hB : HypB C) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hlk : l ≤ 2 * k) :
    eLpNorm (Kl D l) ((2 : ℝ≥0∞) * k / l) (muX D) ≤ ENNReal.ofReal ((l * tau C d k) ^ l) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < (2 * k : ℝ) / l := by positivity
  have hexp : (2 : ℝ≥0∞) * k / l = ENNReal.ofReal ((2 * k : ℝ) / l) := by
    rw [ENNReal.ofReal_div_of_pos hl0, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hY : 0 ≤ (d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hbound := Kl_lintegral_bound D C hC hB k l hk hl hlk
  rw [hexp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le]
  have hcomb : ENNReal.ofReal ((2 * C * l * Real.exp 1) ^ (2 * k)) * ENNReal.ofReal 4 ^ (2 * k) *
      ENNReal.ofReal ((d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k) ^ (2 * k) =
      ENNReal.ofReal ((l * tau C d k) ^ (2 * k)) := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow hY,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← mul_pow]
    congr 2
    unfold tau; ring
  rw [hcomb] at hbound
  have hz : 0 ≤ (l : ℝ) * tau C d k := mul_nonneg hl0.le (tau_nonneg C hC d k)
  calc (∫⁻ x, ‖Kl D l x‖ₑ ^ ((2 * k : ℝ) / l) ∂(muX D)) ^ (1 / ((2 * k : ℝ) / l))
      ≤ ENNReal.ofReal ((l * tau C d k) ^ (2 * k)) ^ (1 / ((2 * k : ℝ) / l)) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ENNReal.ofReal ((l * tau C d k) ^ l) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz, ← Real.rpow_natCast]
        congr 1
        push_cast
        field_simp

/-- The main bound: `∑_i |∫_{R_i} F_k| ≤ 2^k (12 k τ)^k`. -/
lemma main_bound (D : Dec T) (C : ℝ) (hC : 0 < C) (hB : HypB C) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i, ‖cellIntegral k n T i‖ₑ ≤ 2 ^ k * ENNReal.ofReal ((12 * k * tau C d k) ^ k) := by
  have hQ : MemLp (QQ D) ((2 : ℝ≥0∞) * k) (PP D) := by
    have := am_QQ D (2 * k); simpa using this
  have hα : MemLp (alpha D) ((2 : ℝ≥0∞) * k) (PP D) := by
    have := amr_alpha D (2 * k); simpa using this
  have h41 := lemma_4_1 (PP D) (mF D) (mF_le D) k hk (tau C d k) (tau_nonneg C hC d k) (QQ D)
    (alpha D) hQ hα (alpha_sm D) (integral_QQ_pow_zero D k hk) (fun l hl hlk => by
      rw [eLpNorm_condExp_Kl D l]
      exact Kl_eLpNorm_bound D C hC hB k l hk hl hlk)
  exact (sum_cell_le D k hk).trans (by gcongr; exact h41.2)

end VSPSqrt.Thm31Aux

open VSPSqrt in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d k : ℕ), 1 ≤ k → ∀ T : RectPartition (Vec n) (Mat n) d,
      condAbsMean k n T ≤ C ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k := by
  obtain ⟨C, hC, hB⟩ := VSPSqrt.CompBoundAux.component_moment_bound
  refine ⟨1344 * C * Real.exp 1 ^ 2, by positivity, ?_⟩
  intro n d k hk T
  obtain ⟨D⟩ := Thm31Aux.exists_dec T
  have h := Thm31Aux.main_bound D C hC hB k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have htau := Thm31Aux.tau_nonneg C hC d k
  have hreal : condAbsMean k n T ≤ 2 ^ k * (12 * k * Thm31Aux.tau C d k) ^ k := by
    have h1 : ENNReal.ofReal (condAbsMean k n T) = ∑ i, ‖cellIntegral k n T i‖ₑ := by
      unfold condAbsMean
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      simp [ofReal_norm]
    rw [← h1, show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) by simp,
      ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  refine hreal.trans ?_
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hY : (d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k ≤ 7 * ((d : ℝ) + k ^ 2) := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hfact : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hk0.le k
    rw [div_le_iff₀ (by positivity), ← Real.exp_one_pow] at h1
    exact h1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc (2 : ℝ) ^ k * (12 * k * Thm31Aux.tau C d k) ^ k
      = (24 * k * Thm31Aux.tau C d k) ^ k := by rw [← mul_pow]; ring
    _ ≤ (1344 * C * Real.exp 1 * k * ((d : ℝ) + k ^ 2)) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have h0 : 0 ≤ 192 * C * Real.exp 1 * k := by positivity
        calc 24 * (k : ℝ) * Thm31Aux.tau C d k = (192 * C * Real.exp 1 * k) *
              ((d : ℝ) * Real.log 2 + ((k : ℝ) ^ 2 + 18 * k) / 4 + 2 * k) := by
              unfold Thm31Aux.tau; ring
          _ ≤ (192 * C * Real.exp 1 * k) * (7 * ((d : ℝ) + k ^ 2)) :=
              mul_le_mul_of_nonneg_left hY h0
          _ = 1344 * C * Real.exp 1 * k * ((d : ℝ) + k ^ 2) := by ring
    _ = (1344 * C * Real.exp 1) ^ k * (k : ℝ) ^ k * ((d : ℝ) + k ^ 2) ^ k := by
        rw [← mul_pow, ← mul_pow]
    _ ≤ (1344 * C * Real.exp 1) ^ k * (Real.exp 1 ^ k * (k.factorial : ℝ)) *
          ((d : ℝ) + k ^ 2) ^ k := by gcongr
    _ = (1344 * C * Real.exp 1 ^ 2) ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k := by
        rw [show (1344 * C * Real.exp 1 ^ 2) = (1344 * C * Real.exp 1) * Real.exp 1 by ring,
          mul_pow]
        ring
