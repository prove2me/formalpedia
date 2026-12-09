-- Prove2me | solution 1 for CondGeoVerif.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T07:35:57.131536+00:00
-- url     : https://prove2.me/submissions/b6e6b0bc-395d-4f7e-bd3a-ca92f03287b6

import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_02.hex_26.Def_CondGeoVerif_IsRotInvStiefelLaw
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
section A3Source0

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end A3Source0

section A3Source1

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end A3Source1

section A3Source2

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

end A3Source2

section A3Source3

open Set Metric ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

private noncomputable def cgVecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin k) :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

private theorem cg_vecMat_norm {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖cgVecMat W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  simpa only [cgVecMat, Finset.univ_product_univ, Finset.sum_product,
    Real.norm_eq_abs, sq_abs] using
    (Finset.sum_product (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
      (f := fun p : Fin d × Fin k => W p.1 p.2 ^ 2))

private theorem cg_vecMat_dist {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dist (cgVecMat W) (cgVecMat W') = frob (W-W') := by
  rw [dist_eq_norm, ← cg_vecMat_norm]
  rfl

theorem cg_stiefel_frob {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : frob W = Real.sqrt k := by
  have hh : Wᵀ * W = 1 := hW
  have hcol (j : Fin k) : ∑ i : Fin d, W i j ^ 2 = 1 := by
    have H := congrFun (congrFun hh j) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two] at H ⊢
    exact H
  unfold frob
  congr 1
  rw [Finset.sum_comm]
  simp [hcol]

/-- At fixed feature count, the logarithm of the number of frame candidates
grows at most linearly with ambient dimension. -/
theorem cg_stiefel_finite_net (d k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Net : Finset (Matrix (Fin d) (Fin k) ℝ), (↑Net : Set _) ⊆ stiefel d k ∧
      (∀ W ∈ stiefel d k, ∃ V ∈ Net, frob (W-V) ≤ ρ) ∧
      (Net.card : ℝ) ≤ ((Real.sqrt k + ρ/2)/(ρ/2)) ^ (d*k) := by
  classical
  let A := cgVecMat '' stiefel d k
  have hA (z : EuclideanSpace ℝ (Fin d × Fin k)) (hz : z ∈ A) :
      ‖z‖ ≤ Real.sqrt k := by
    rcases hz with ⟨W, hW, rfl⟩
    rw [cg_vecMat_norm, cg_stiefel_frob hW]
  obtain ⟨S, hS, hnet, hc⟩ := cg_internal_net_of_bounded
    (A := A) (Real.sqrt_nonneg k) (show 0 < ρ/2 by linarith) hA
  let decode (z : EuclideanSpace ℝ (Fin d × Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
    fun i j => z (i,j)
  have he (z : EuclideanSpace ℝ (Fin d × Fin k)) : cgVecMat (decode z) = z := by
    ext p; rfl
  have hd (W : Matrix (Fin d) (Fin k) ℝ) : decode (cgVecMat W) = W := by
    ext i j; rfl
  refine ⟨S.image decode, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨W, hW, rfl⟩ := hS hz
    simpa [hd] using hW
  · intro W hW
    obtain ⟨z, hz, hzdist⟩ := hnet (cgVecMat W) ⟨W,hW,rfl⟩
    refine ⟨decode z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    rw [← cg_vecMat_dist, he]
    linarith
  · have hcard := (show ((S.image decode).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_image_le)
    refine hcard.trans ?_
    simpa [finrank_euclideanSpace] using hc

end CondGeoVerif

end A3Source3

section A3Source4

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_splitU_coord {k D : ℕ} (x : Vec (k+D)) (i : Fin k) :
    splitU x i = x (Fin.castAdd D i) := by
  classical
  have H (a : Fin (k+D)) : a.val = i.val ↔ a = Fin.castAdd D i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+D), (if a.val = i.val then (1:ℝ) else 0)*x a) = _
  simp [H, ite_mul]

theorem cg_splitU_continuous {k D : ℕ} : Continuous (splitU : Vec (k+D) → Vec k) :=
  cg_matVec_continuous (coordFrame (k+D) k)ᵀ

theorem cg_splitZ_continuous {k D : ℕ} : Continuous (splitZ : Vec (k+D) → Vec D) := by
  unfold splitZ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin (k+D) => ℝ) (Fin.natAdd k i)))

set_option maxHeartbeats 800000 in
theorem cg_gauss_split_blocks (k D : ℕ) :
    (gauss (k+D)).map (fun x => (splitU x, splitZ x)) = (gauss k).prod (gauss D) := by
  let G := gaussianReal 0 1
  let s (x : Fin (k+D) → ℝ) : (Fin k → ℝ) × (Fin D → ℝ) :=
    (fun i => x (Fin.castAdd D i), fun i => x (Fin.natAdd k i))
  have hs : MeasurePreserving s (Measure.pi (fun _ : Fin (k+D) => G))
      ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))) := by
    have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin D => ℝ)
      (fun _ => G) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm
    have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin D => ℝ) (fun _ => G)
    convert h2.comp h1 using 1
    funext x
    apply Prod.ext
    · funext i
      change x (Fin.castAdd D i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inl i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    · funext i
      change x (Fin.natAdd k i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inr i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  let to₁ := (WithLp.toLp 2 : (Fin k → ℝ) → Vec k)
  let to₂ := (WithLp.toLp 2 : (Fin D → ℝ) → Vec D)
  let to₀ := (WithLp.toLp 2 : (Fin (k+D) → ℝ) → Vec (k+D))
  have m₁ : Measurable to₁ := (PiLp.continuous_toLp 2 _).measurable
  have m₂ : Measurable to₂ := (PiLp.continuous_toLp 2 _).measurable
  have m₀ : Measurable to₀ := (PiLp.continuous_toLp 2 _).measurable
  have hm : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  calc
    _ = (Measure.pi (fun _ : Fin (k+D) => G)).map ((Prod.map to₁ to₂) ∘ s) := by
      have h := (map_pi_eq_stdGaussian (ι := Fin (k+D))).symm
      change ((gauss (k+D)).map (fun x => (splitU x, splitZ x))) = _
      rw [show gauss (k+D) = (Measure.pi (fun _ : Fin (k+D) => G)).map to₀ from h,
        Measure.map_map hm m₀]
      congr 1
      funext x
      apply Prod.ext
      · ext i
        exact cg_splitU_coord (to₀ x) i
      · rfl
    _ = ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))).map
          (Prod.map to₁ to₂) := by
      rw [← Measure.map_map (m₁.prodMap m₂) hs.measurable, hs.map_eq]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ m₁ m₂]
      exact congrArg₂ Measure.prod (map_pi_eq_stdGaussian (ι := Fin k))
        (map_pi_eq_stdGaussian (ι := Fin D))

theorem cg_hidden_coordinates_map {k D : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) :
    (gauss (k+D)).map (fun x => (splitU x, matVec Vᵀ (splitZ x))) = (gauss k).prod (gauss k) := by
  have hm := cg_splitU_continuous (k := k) (D := D) |>.measurable.prodMk
    (cg_splitZ_continuous (k := k) (D := D)).measurable
  have hm' := (cg_matVec_continuous Vᵀ).measurable
  have H : (fun x : Vec (k+D) => (splitU (k := k) (D := D) x, matVec Vᵀ (splitZ x))) =
      Prod.map (id : Vec k → Vec k) (matVec Vᵀ) ∘
        (fun x : Vec (k+D) => (splitU x,splitZ x)) := rfl
  rw [H, ← Measure.map_map (measurable_id.prodMap hm') hm, cg_gauss_split_blocks,
      ← Measure.map_prod_map _ _ measurable_id hm', Measure.map_id, cg_gauss_frame_map hV]

end CondGeoVerif

end A3Source4

section A3Source5

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_sqrtGram_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (sqrtGram A)ᵀ = sqrtGram A := by
  have H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᵀ * A))).isHermitian
  simpa [sqrtGram, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H

noncomputable def cgHiddenFrame {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) : Matrix (Fin (k+D)) (Fin k) ℝ :=
  fun i j => Fin.addCases (fun a => A a j) (fun b => (V * sqrtGram A) b j) i

theorem cg_hiddenFrame_gram {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) :
    (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V =
      Aᵀ * A + (V * sqrtGram A)ᵀ * (V * sqrtGram A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, Matrix.mul_apply]

theorem cg_hiddenFrame_stiefel {k D : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsContraction A) {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) : cgHiddenFrame A V ∈ stiefel (k+D) k := by
  have ha : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 - Aᵀ * A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hs : sqrtGram A * sqrtGram A = 1 - Aᵀ * A := CFC.sqrt_mul_sqrt_self _ ha
  have hv : Vᵀ * V = 1 := hV
  change (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V = 1
  rw [cg_hiddenFrame_gram, Matrix.transpose_mul, cg_sqrtGram_symm]
  have heq : sqrtGram A * Vᵀ * (V * sqrtGram A) = sqrtGram A * (Vᵀ * V) * sqrtGram A := by
    simp only [Matrix.mul_assoc]
  rw [heq, hv, mul_one, hs]
  abel

theorem cg_hiddenFrame_value {k D : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : matVec Aᵀ (splitU x) + matVec (sqrtGram A) (matVec Vᵀ (splitZ x)) =
      matVec (cgHiddenFrame A V)ᵀ x := by
  rw [cg_matVec_mul, ← cg_sqrtGram_symm A, ← Matrix.transpose_mul]
  ext i
  change (∑ j : Fin k, A j i * splitU x j) +
    (∑ j : Fin D, (V * sqrtGram A) j i * splitZ x j) =
      ∑ j : Fin (k+D), cgHiddenFrame A V j i * x j
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, cg_splitU_coord, splitZ]

theorem cg_hiddenFrame_prediction {k D : ℕ} (g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : hiddenComp g A V x = frameRule g (cgHiddenFrame A V) x := by
  unfold hiddenComp frameRule
  rw [cg_hiddenFrame_value]

theorem cg_hiddenComp_proper {k D : ℕ} {F : Set (Vec k → Bool)} {g : Vec k → Bool}
    (hg : g ∈ F) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsContraction A)
    {V : Matrix (Fin D) (Fin k) ℝ} (hV : V ∈ stiefel D k) :
    hiddenComp g A V ∈ projClass F (k+D) :=
  ⟨g,hg,cgHiddenFrame A V,cg_hiddenFrame_stiefel hA hV,funext (cg_hiddenFrame_prediction g A V)⟩

end CondGeoVerif

end A3Source5

section A3Source6

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (y : Vec m) :
    ⟪matVec W x,y⟫ = ⟪x, matVec Wᵀ y⟫ := by
  have H : Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  simpa only [Matrix.toEuclideanLin_apply, matVec] using
    (show ⟪W.toEuclideanLin x, y⟫ = ⟪x,Wᵀ.toEuclideanLin y⟫ by
      rw [H, LinearMap.adjoint_inner_right])

theorem cg_gauss_linear_char {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (y : Vec m) :
    charFun ((gauss n).map (matVec W)) y = charFun (gauss n) (matVec Wᵀ y) := by
  have hm := (cg_matVec_continuous W).measurable
  rw [charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  congr 1
  funext x
  rw [cg_matVec_adjoint]

theorem cg_gauss_linear_map_eq_of_gram {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin p) ℝ) (h : W * Wᵀ = V * Vᵀ) :
    (gauss n).map (matVec W) = (gauss p).map (matVec V) := by
  letI : IsProbabilityMeasure ((gauss n).map (matVec W)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous W).measurable.aemeasurable
  letI : IsProbabilityMeasure ((gauss p).map (matVec V)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous V).measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext y
  rw [cg_gauss_linear_char, cg_gauss_linear_char, charFun_stdGaussian, charFun_stdGaussian]
  have hw : ‖matVec Wᵀ y‖ ^ 2 = ⟪y, matVec (W * Wᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hv : ‖matVec Vᵀ y‖ ^ 2 = ⟪y, matVec (V * Vᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hs : ‖matVec Wᵀ y‖ ^ 2 = ‖matVec Vᵀ y‖ ^ 2 := by rw [hw,hv,h]
  have he : ‖matVec Wᵀ y‖ = ‖matVec Vᵀ y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  rw [he]

/-- Concatenation of two frame matrices. -/
noncomputable def cgJoinCols {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) :
    Matrix (Fin D) (Fin (k+k)) ℝ :=
  fun i j => Fin.addCases (fun a => V i a) (fun b => W i b) j

theorem cg_joinCols_gram_eq {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (cgJoinCols V W)ᵀ * cgJoinCols V W = (cgJoinCols V' W')ᵀ * cgJoinCols V' W' := by
  have hVV : Vᵀ * V = 1 := hV
  have hWW : Wᵀ * W = 1 := hW
  have hVV' : V'ᵀ * V' = 1 := hV'
  have hWW' : W'ᵀ * W' = 1 := hW'
  have hrev : Wᵀ * V = W'ᵀ * V' := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
  ext i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · have hh := congrFun (congrFun (hVV.trans hVV'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun h i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun hrev i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun (hWW.trans hWW'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh

theorem cg_joinCols_split {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (z : Vec D) :
    (splitU (matVec (cgJoinCols V W)ᵀ z), splitZ (matVec (cgJoinCols V W)ᵀ z)) =
      (matVec Vᵀ z, matVec Wᵀ z) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [cg_splitU_coord]
    change (∑ j, cgJoinCols V W j (Fin.castAdd k i) * z j) = ∑ j, V j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]
  · ext i
    change (∑ j, cgJoinCols V W j (Fin.natAdd k i) * z j) = ∑ j, W j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]

theorem cg_gauss_joint_frames_of_cross {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) =
      (gauss E).map (fun z => (matVec V'ᵀ z,matVec W'ᵀ z)) := by
  have hCov : (cgJoinCols V W)ᵀ * ((cgJoinCols V W)ᵀ)ᵀ =
      (cgJoinCols V' W')ᵀ * ((cgJoinCols V' W')ᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using cg_joinCols_gram_eq V W V' W' hV hW hV' hW' h
  have h1 := cg_gauss_linear_map_eq_of_gram _ _ hCov
  let S (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hS : Measurable S := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have H := congrArg (Measure.map S) h1
  rw [Measure.map_map hS (cg_matVec_continuous _).measurable,
      Measure.map_map hS (cg_matVec_continuous _).measurable] at H
  have hL : S ∘ matVec (cgJoinCols V W)ᵀ = fun z => (matVec Vᵀ z, matVec Wᵀ z) :=
    funext (cg_joinCols_split V W)
  have hR : S ∘ matVec (cgJoinCols V' W')ᵀ = fun z => (matVec V'ᵀ z, matVec W'ᵀ z) :=
    funext (cg_joinCols_split V' W')
  rw [hL,hR] at H
  exact H

end CondGeoVerif

end A3Source6

section A3Source7

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_gauss_norm_sq_integrable (D : ℕ) :
    Integrable (fun z : Vec D => ‖z‖ ^ 2) (gauss D) := by
  simpa [matVec] using cg_matVec_integrable_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)

theorem cg_gauss_norm_sq_mean (D : ℕ) :
    (∫ z : Vec D, ‖z‖ ^ 2 ∂(gauss D)) = D := by
  have H := cg_matVec_mean_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)
  have hc : (1 : Matrix (Fin D) (Fin D) ℝ) ∈ ProjLikeRetr.Stiefel.stiefel D D := by
    change (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * 1 = 1
    simp
  simpa [matVec,cg_stiefel_frob hc,Real.sq_sqrt] using H

theorem cg_unit_inner_gaussian {D : ℕ} (u : Vec D) (hu : ‖u‖ = 1) :
    (gauss D).map (fun z => ⟪u,z⟫) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (Vec D) := innerSL ℝ u
  change (stdGaussian (Vec D)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  simp [innerSL_apply_norm,hu]

/-- Jensen for the positive exponential in lower-integral form, even when the
right-hand side is infinite. -/
theorem cg_exp_jensen_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  let G (x : X) := Real.exp (f x)
  by_cases hh : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) = ⊤
  · rw [show (fun x => ENNReal.ofReal (Real.exp (f x))) =
      (fun x => ENNReal.ofReal (G x)) from rfl,hh]
    exact le_top
  · have hm : Measurable G := Real.continuous_exp.measurable.comp hf
    have hG : Integrable G μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm G).mpr (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, G] at *
      exact lt_top_iff_ne_top.mpr hh)⟩
    have H := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun x => mem_univ (f x)) hi hG
    change ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal H

set_option maxHeartbeats 800000 in
theorem cg_gaussian_exp_square {a : ℝ} (ha : a < 1/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*x^2)) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal ((1-2*a)^ (-(1/2 : ℝ))) := by
  let b := 1/2-a
  have hb : 0 < b := sub_pos.mpr ha
  have hc : 0 < 1-2*a := by linarith
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcalc (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (a*x^2) = C * Real.exp (-b*x^2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, gaussianPDF]
  simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),hcalc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul C)
        (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le),
      integral_const_mul, integral_gaussian]
  congr 1
  dsimp [C]
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  have he : (Real.pi / b) / (2 * Real.pi) = (1-2*a)⁻¹ := by
    field_simp [Real.pi_pos.ne',hb.ne',hc.ne']
    dsimp [b]
    ring
  rw [he, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hc.le]

end CondGeoVerif

end A3Source7

section A3Source8

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_unit_rotation {D : ℕ} (u v : Vec D) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ R : Vec D ≃ₗᵢ[ℝ] Vec D, R u = v := by
  by_cases hn : u+v = 0
  · exact ⟨LinearIsometryEquiv.neg ℝ, (neg_eq_of_add_eq_zero_right hn)⟩
  let R := (ℝ ∙ (u+v)).reflection
  have hh : 2 * ⟪u+v,u⟫ = ‖u+v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_comm v u]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu,hv]
    ring
  have hn' : 0 < ‖u+v‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hs : 2 * (⟪u+v,u⟫ / ‖u+v‖^2) = 1 := by
    rw [← mul_div_assoc,hh,div_self hn'.ne']
  refine ⟨R,?_⟩
  dsimp only [R]
  rw [Submodule.reflection_singleton_apply]
  have hTwo (x : Vec D) : (2:ℕ) • x = (2:ℝ) • x := by simp [two_nsmul,two_smul]
  rw [hTwo, smul_smul, RCLike.ofReal_real_eq_id, id_eq, hs, one_smul]
  abel

theorem cg_matrix_rotation {D : ℕ} (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin D) ℝ, ∀ z, matVec O z = R z := by
  let O : Matrix (Fin D) (Fin D) ℝ := Matrix.toEuclideanLin.symm R.toLinearEquiv.toLinearMap
  have hL : O.toEuclideanLin = R.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hm (x : Vec D) : matVec O x = R x := by
    calc
      _ = O.toEuclideanLin x := (Matrix.toEuclideanLin_apply O x).symm
      _ = _ := by rw [hL]; rfl
  refine ⟨O,?_,hm⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  change matVec (Oᵀ*O) z = matVec (1 : Matrix (Fin D) (Fin D) ℝ) z
  rw [← cg_matVec_mul]
  have h1 : matVec (1 : Matrix (Fin D) (Fin D) ℝ) z = z := by simp [matVec]
  rw [h1]
  apply ext_inner_left ℝ
  intro x
  rw [← cg_matVec_adjoint O x (matVec O z), hm,hm,R.inner_map_map]

noncomputable def cgFrameColumn {D k : ℕ} (V : Matrix (Fin D) (Fin k) ℝ) (j : Fin k) : Vec D :=
  WithLp.toLp 2 (fun i => V i j)

theorem cg_frameColumn_measurable {D k : ℕ} (j : Fin k) :
    Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem cg_frameColumn_norm {D k : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) (j : Fin k) : ‖cgFrameColumn V j‖ = 1 := by
  have H : Vᵀ*V = 1 := hV
  have H' := congrFun (congrFun H j) j
  have hs : ‖cgFrameColumn V j‖^2 = (1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [cgFrameColumn,Matrix.mul_apply,pow_two] using H'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem cg_frameColumn_invariant {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    (ν.map (fun W => cgFrameColumn W j)).map R = ν.map (fun W => cgFrameColumn W j) := by
  obtain ⟨O,hO,hEq⟩ := cg_matrix_rotation R
  let L (W : Matrix (Fin D) (Fin k) ℝ) := O*W
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro l
    change Measurable (fun W : Matrix (Fin D) (Fin k) ℝ => ∑ p, O i p * W p l)
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_pi_apply l : Measurable (fun y : Fin k → ℝ => y l)).comp
        (measurable_pi_apply p : Measurable (fun W : Fin D → Fin k → ℝ => W p)))
  rw [Measure.map_map R.continuous.measurable (cg_frameColumn_measurable j)]
  have he : (R ∘ (fun W => cgFrameColumn W j)) = (fun W => cgFrameColumn W j) ∘ L := by
    funext W
    change R (cgFrameColumn W j) = cgFrameColumn (O*W) j
    rw [← hEq]
    rfl
  rw [he, ← Measure.map_map (cg_frameColumn_measurable j) hL, hν.2 O hO]

end CondGeoVerif

end A3Source8

section A3Source9

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 900000

namespace CondGeoVerif

theorem cg_radial_exp {D : ℕ} (ν : Measure (Vec D))
    (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (u : Vec D) (hu : ‖u‖ = 1) (a : ℝ) (z : Vec D) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖z‖^2 * ⟪u,x⟫^2)) ∂ν) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2)) ∂ν := by
  by_cases hz : z = 0
  · simp [hz]
  let v := ‖z‖⁻¹ • z
  have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R,hR⟩ := cg_unit_rotation u v hu hv
  have hscale : z = ‖z‖ • R u := by
    rw [hR]
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  let T (x : Vec D) := ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2))
  have hT : Measurable T := by dsimp [T]; fun_prop
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2)) = T (R x) := by
    dsimp [T]
    have hi : ⟪z,R x⟫ = ‖z‖ * ⟪u,x⟫ := by
      conv_lhs => rw [hscale,real_inner_smul_left,R.inner_map_map]
    rw [hi]
    congr 2
    ring
  simp_rw [he]
  change (∫⁻ x, T (R x) ∂ν) = ∫⁻ x, T x ∂ν
  rw [← lintegral_map hT R.continuous.measurable,hν]

/-- On a rotationally invariant unit sphere, a squared linear projection has
a Gaussian upper bound on its positive exponential moment. -/
theorem cg_spherical_exp {D : ℕ} (hD : 0 < D) (ν : Measure (Vec D))
    [IsProbabilityMeasure ν] (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (hSphere : ∀ᵐ x ∂ν, ‖x‖ = 1) (u : Vec D) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * ⟪u,x⟫^2)) ∂ν) ≤
      ENNReal.ofReal ((1 - 2*t/(D : ℝ)) ^ (-(1/2:ℝ))) := by
  let a := t/(D : ℝ)
  let μ := gauss D
  let f (x z : Vec D) := ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2))
  let g (z x : Vec D) := ENNReal.ofReal (Real.exp (a*⟪z,x⟫^2))
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ha : a < 1/2 := (div_lt_iff₀ hD').mpr (by linarith)
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2)) ≤ ∫⁻ z, f x z ∂μ := by
    let j (z : Vec D) := (a*⟪u,x⟫^2) * ‖z‖^2
    have hm : Measurable j := by dsimp [j]; fun_prop
    have hi : Integrable j μ := (cg_gauss_norm_sq_integrable D).const_mul _
    have hj : (∫ z, j z ∂μ) = t*⟪u,x⟫^2 := by
      unfold j μ
      rw [integral_const_mul, cg_gauss_norm_sq_mean]
      dsimp [a]
      field_simp
    have H := cg_exp_jensen_lintegral hm hi
    rw [hj] at H
    exact H.trans_eq (lintegral_congr (fun z => by dsimp [j,f]; congr 2; ring))
  have hf : Measurable (Function.uncurry f) := by dsimp [f, Function.uncurry]; fun_prop
  have hg : Measurable (Function.uncurry g) := by dsimp [g, Function.uncurry]; fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, f x z ∂μ ∂ν := lintegral_mono he
    _ = ∫⁻ z, ∫⁻ x, f x z ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ z, ∫⁻ x, g z x ∂ν ∂μ := lintegral_congr (fun z => cg_radial_exp ν hν u hu a z)
    _ = ∫⁻ x, ∫⁻ z, g z x ∂μ ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ _ : Vec D, ENNReal.ofReal ((1-2*a)^ (-(1/2:ℝ))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSphere] with x hx
      have hh : Measurable (fun z : Vec D => ⟪x,z⟫) := by fun_prop
      have hF : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (a*z^2))) := by fun_prop
      dsimp only [g,μ]
      simp_rw [real_inner_comm x]
      rw [← lintegral_map hF hh, cg_unit_inner_gaussian x hx, cg_gaussian_exp_square ha]
    _ = _ := by
      simp only [lintegral_const, measure_univ, mul_one]
      congr 2
      dsimp [a]
      ring

end CondGeoVerif

end A3Source9

section A3Source10

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 850000

namespace CondGeoVerif

theorem cg_frame_entry_inner {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (i j : Fin k) :
    (Vᵀ*W) i j = ⟪cgFrameColumn V i,cgFrameColumn W j⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cgFrameColumn,Matrix.mul_apply,dotProduct,mul_comm]

theorem cg_frameColumn_sphere {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) :
    ∀ᵐ x ∂(ν.map (fun W => cgFrameColumn W j)), ‖x‖ = 1 := by
  apply ae_iff.mpr
  have hS : MeasurableSet {a : Vec D | ¬‖a‖ = 1} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [Measure.map_apply (cg_frameColumn_measurable j) hS]
  refine measure_mono_null ?_ hν.1
  intro W hW hw
  exact hW (cg_frameColumn_norm hw j)

theorem cg_stiefel_entry_exp {D k : ℕ} (hD : 0 < D)
    (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hν : IsRotInvStiefelLaw ν) (i j : Fin k) (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (t*((p.1ᵀ*p.2) i j)^2)) ∂(ν.prod ν)) ≤
      ENNReal.ofReal ((1 - 2*t/(D:ℝ))^(-(1/2:ℝ))) := by
  let M := ν.map (fun W => cgFrameColumn W j)
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (cg_frameColumn_measurable j).aemeasurable
  let B : ℝ≥0∞ := ENNReal.ofReal ((1-2*t/(D:ℝ))^(-(1/2:ℝ)))
  let f (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    ENNReal.ofReal (Real.exp (t*⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫^2))
  have hmI : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      ⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫) :=
    continuous_inner.measurable.comp (((cg_frameColumn_measurable i).comp measurable_fst).prodMk
      ((cg_frameColumn_measurable j).comp measurable_snd))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmI.pow_const 2)))
  have htS : ∀ᵐ V ∂ν, V ∈ stiefel D k := ae_iff.mpr hν.1
  have H (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) :
      (∫⁻ W, f (V,W) ∂ν) ≤ B := by
    let u := cgFrameColumn V i
    have hu : ‖u‖=1 := cg_frameColumn_norm hV i
    have hm' : Measurable (fun x : Vec D => ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2))) := by fun_prop
    have H := cg_spherical_exp hD M (cg_frameColumn_invariant ν hν j)
      (cg_frameColumn_sphere ν hν j) u hu t ht
    rw [← lintegral_map hm' (cg_frameColumn_measurable j)]
    exact H
  simp_rw [cg_frame_entry_inner]
  change ∫⁻ p, f p ∂(ν.prod ν) ≤ B
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : ∀ᵐ V ∂ν, (∫⁻ W, f (V,W) ∂ν) ≤ (fun _ => B) V :=
    htS.mono (fun V hV => H V hV)
  exact (lintegral_mono_ae hbound).trans_eq (by simp)

theorem cg_finite_exp_sum_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {N : ℝ} (hN : 0 < N) (hc : (Fintype.card I : ℝ) = N) {B : ℝ≥0∞}
    (hE : ∀ i, (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, X i x)) ∂μ) ≤ B := by
  let c := 1/N
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hcN : c*N=1 := by dsimp[c]; field_simp
  have hweight : (∑ _ : I, c) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_comm,hcN]
  have hpoint (x : Ω) : Real.exp (∑ i, X i x) ≤ ∑ i, c * Real.exp (N*X i x) := by
    have H := convexOn_exp.map_sum_le (t := (Finset.univ : Finset I))
      (w := fun _ => c) (p := fun i => N * X i x) (fun _ _ => hcp) hweight (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at H
    simpa only [← mul_assoc,hcN,one_mul] using H
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, c * Real.exp (N*X i x)) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpoint x))
    _ = ∑ i, ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hcp (Real.exp_pos _).le),
        ENNReal.ofReal_mul hcp]
      have hm (i : I) : Measurable (fun x => ENNReal.ofReal (Real.exp (N * X i x))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hX i)))
      have hm' (i : I) : Measurable (fun x => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (N * X i x))) :=
        measurable_const.mul (hm i)
      rw [lintegral_finsetSum (Finset.univ : Finset I) (fun i _ => hm' i)]
      exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (hm i))
    _ ≤ ∑ _ : I, ENNReal.ofReal c * B :=
      Finset.sum_le_sum (fun i _ => by gcongr; exact hE i)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),hc,mul_comm N c,hcN,ENNReal.ofReal_one,one_mul]

end CondGeoVerif

end A3Source10

section A3Source11

open MeasureTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

/-- **Lemma B.4 (Haar-frame overlap moments)** (Chen, *The Conditional Geometry of Statistical
Verification*, manuscript, October 2026, sha256 07a66d18…, §B.4, p.26 = PDF p.29). Let `V, W` be
independent uniform elements of the Stiefel manifold of orthonormal `k`-frames in `ℝᴰ`. For
`0 ≤ t < D/(2k²)`, `E exp{t‖VᵀW‖_F²} ≤ (1 − 2tk²/D)^{−1/2}`. The proof is valid for `k = 1`.

**Formalization Note** The uniform law is any rotation-invariant probability measure carried by
the Stiefel set (`IsRotInvStiefelLaw`), which is the Haar law; independence is the product
`ν ⊗ ν`. The expectation is a lower Lebesgue integral of the nonnegative integrand, so no
integrability is presupposed. -/
theorem lemma_B_4 {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < D / (2 * k ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ * p.2) ^ 2))
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
      ≤ ENNReal.ofReal ((1 - 2 * t * k ^ 2 / D) ^ (-(1 / 2 : ℝ))) := by
  let Q : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := Q.prod Q
  let N := (k:ℝ)^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by omega
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ht' : t*N < D/2 := by
    have H := (lt_div_iff₀ (show 0 < 2*(k:ℝ)^2 by positivity)).mp ht
    dsimp [N]
    linarith
  let B : ℝ≥0∞ := ENNReal.ofReal ((1 - 2*t*N/(D:ℝ))^(-(1/2:ℝ)))
  let x (i : Fin k × Fin k) (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    t * ((p.1ᵀ*p.2) i.1 i.2)^2
  have hxm (i : Fin k × Fin k) : Measurable (x i) := by
    dsimp [x]
    simp_rw [cg_frame_entry_inner]
    have hm (j : Fin k) : Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) :=
      cg_frameColumn_measurable j
    have h : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.1 i.1) := (hm i.1).comp measurable_fst
    have h' : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.2 i.2) := (hm i.2).comp measurable_snd
    exact measurable_const.mul ((continuous_inner.measurable.comp (h.prodMk h')).pow_const _)
  have hpt (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :
      t * frob (p.1ᵀ*p.2)^2 = ∑ i : Fin k × Fin k, x i p := by
    unfold frob
    rw [Real.sq_sqrt (by positivity)]
    simp [x, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  have hE (i : Fin k × Fin k) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (N * x i p)) ∂L) ≤ B := by
    have H := cg_stiefel_entry_exp hD Q hν i.1 i.2 (t*N) ht'
    unfold L
    change (∫⁻ p, ENNReal.ofReal (Real.exp (N * (t*((p.1ᵀ*p.2) i.1 i.2)^2))) ∂(Q.prod Q)) ≤ B
    simpa [B, mul_assoc, mul_comm N t, mul_left_comm] using H
  have hc : (Fintype.card (Fin k × Fin k) : ℝ) = N := by simp [N,pow_two]
  have h := cg_finite_exp_sum_bound L x hxm hN hc hE
  change (∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ*p.2)^2)) ∂L) ≤ _
  simp_rw [hpt]
  simpa [B,N,mul_assoc] using h

end CondGeoVerif


end A3Source11
open MeasureTheory ProjLikeRetr.Stiefel CondGeoVerif
open scoped Matrix ENNReal NNReal Topology

theorem solution {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < D / (2 * k ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ * p.2) ^ 2))
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
      ≤ ENNReal.ofReal ((1 - 2 * t * k ^ 2 / D) ^ (-(1 / 2 : ℝ))) := by
  exact CondGeoVerif.lemma_B_4 hk hkD ν hν t ht0 ht
#print axioms solution
