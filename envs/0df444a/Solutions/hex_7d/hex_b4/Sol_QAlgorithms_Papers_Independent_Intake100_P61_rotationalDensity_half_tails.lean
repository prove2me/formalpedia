-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.rotationalDensity_half_tails
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:26:11.476282+00:00
-- url     : https://prove2.me/submissions/09fcaa0a-fabb-48c4-8288-45338e2c2051

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped ENNReal Topology
namespace ChiProof
abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
def energy {n : ℕ} (z : Fin n → ℝ) := ∑ i, (z i)^2
lemma oneSquare (t : ℝ) (ht : 0 < 1 - 2*t) :
    (∫ z : ℝ, exp (t*z^2) ∂gaussianReal 0 1) = exp (-log (1-2*t)/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have eq (z : ℝ) : gaussianPDFReal 0 1 z • exp (t*z^2) =
      (√(2*π))⁻¹ * exp (-((1-2*t)/2)*z^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,exp_half,exp_neg,exp_log ht]
  rw [show π / ((1 - 2*t)/2) = (2*π)*(1-2*t)⁻¹ by field_simp,
    Real.sqrt_mul (show 0 ≤ 2*π by positivity),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
open Matrix WithLp QAlgorithms.Papers.Independent.Intake100.P61
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Rot (m : ℕ) := Matrix.unitaryGroup (Fin m) ℝ
variable {m : ℕ}
def act (U : Rot m) (x : Vec m) := (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ x
lemma energyV (x : Vec m) : energy x = vectorSquare x := by
  simp [energy,vectorSquare,Real.norm_eq_abs,sq_abs]
lemma isoDot (U : Rot m) (x y : Vec m) : realDot (act U x) (act U y) = realDot x y := by
  let M : Matrix (Fin m) (Fin m) ℝ := U
  have e : Mᵀ * M = 1 := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact U.property.1
  change (M *ᵥ x) ⬝ᵥ M *ᵥ y = x ⬝ᵥ y
  rw [← vecMul_transpose M x,← dotProduct_mulVec,mulVec_mulVec,e,one_mulVec]
lemma self (x : Vec m) : realDot x x = vectorSquare x := by
  simp [realDot,vectorSquare,Real.norm_eq_abs,sq_abs,pow_two]
lemma isoV (U : Rot m) (x : Vec m) : vectorSquare (act U x) = vectorSquare x := by
  rw [← self,isoDot,self]
def ortho (U : Rot m) : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℝ)
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        exact isoV U x.ofLp }
    (by
      intro y
      refine ⟨Matrix.toEuclideanLin (star (U : Matrix (Fin m) (Fin m) ℝ)) y,?_⟩
      change Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℝ) _ = _
      rw [Matrix.toEuclideanLin_apply,Matrix.toEuclideanLin_apply]
      simp only [ofLp_toLp,mulVec_mulVec,U.property.2,one_mulVec,toLp_ofLp])
lemma lawInv (U : Rot m) : (law m).map (act U) = law m := by
  have h1 := (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable
  have h2 := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable
  have h : act U = ofLp ∘ ((ortho U) ∘ toLp 2) := rfl
  rw [h,← Measure.map_map h2 ((ortho U).continuous.measurable.comp h1),
    ← Measure.map_map (ortho U).continuous.measurable h1]
  unfold law
  rw [map_pi_eq_stdGaussian,stdGaussian_map,← map_pi_eq_stdGaussian,Measure.map_map h2 h1]
  exact Measure.map_id
lemma transit (x y : Vec m) (h : ‖toLp 2 x‖ = ‖toLp 2 y‖) :
    ∃ U : Rot m, act U x = y := by
  let f := Submodule.reflection (ℝ ∙ (toLp 2 x - toLp 2 y))ᗮ
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  refine ⟨⟨_,f.toMatrix_mem_unitaryGroup b b⟩,?_⟩
  have a := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap (toLp 2 x)
  have e : f.toLinearEquiv.toLinearMap (toLp 2 x) = toLp 2 y := Submodule.reflection_sub h
  rw [e] at a
  have rep (z : Vec m) : ⇑(b.toBasis.repr (toLp 2 z)) = z := by
    funext j
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  rw [rep,rep] at a
  exact a

lemma right (mu : Measure (Rot m)) [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu] :
    Measure.IsMulRightInvariant mu := by
  have hi : mu.inv = mu := by
    ext s hs
    have a : MeasurableSet ((fun z : Rot m × Rot m => z.1 * z.2) ⁻¹' s) :=
      measurable_mul hs
    have h := (Measure.prod_apply (μ:=mu.inv) (ν:=mu) a).symm.trans (Measure.prod_apply_symm a)
    change (∫⁻ u, mu ((fun v => u*v) ⁻¹' s) ∂mu.inv) =
      ∫⁻ v, mu.inv ((fun u => u*v) ⁻¹' s) ∂mu at h
    simp only [measure_preimage_mul,measure_preimage_mul_right,lintegral_const,measure_univ,mul_one] at h
    have q : mu.inv Set.univ = 1 := by rw [Measure.inv_apply,Set.inv_univ,measure_univ]
    simpa [q] using h.symm
  rw [← hi]
  infer_instance

lemma actCont : Continuous (fun z : Rot m × Vec m => act z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

lemma transfer (mu : Measure (Rot m)) [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (x : Vec m) (hx : x ≠ 0) (s : Set (Vec m)) (hs : MeasurableSet s)
    (cone : ∀ z ∈ s, ∀ c : ℝ, c • z ∈ s) :
    mu {U | act U x ∈ s} ≤ law m s := by
  letI := right mu
  let e := {z : Rot m × Vec m | act z.1 z.2 ∈ s}
  have he : MeasurableSet e := actCont.measurable hs
  have a : mu.prod (law m) e = law m s := by
    rw [Measure.prod_apply he]
    have q (U : Rot m) : law m (Prod.mk U ⁻¹' e) = law m s := by
      change law m (act U ⁻¹' s) = _
      have cm : Continuous (act U) := continuous_const.matrix_mulVec continuous_id
      exact (Measure.map_apply cm.measurable hs).symm.trans (congrArg (fun ν => ν s) (lawInv U))
    simp_rw [q]
    simp
  rw [← a,Measure.prod_apply_symm he]
  calc
    _ = ∫⁻ _ : Vec m, mu {U | act U x ∈ s} ∂law m := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      let c := ‖toLp 2 y‖ / ‖toLp 2 x‖
      have xn : ‖toLp 2 x‖ ≠ 0 := by
        apply norm_ne_zero_iff.mpr
        intro h
        apply hx
        exact congrArg ofLp h
      have h : ‖toLp 2 (c • x)‖ = ‖toLp 2 y‖ := by
        change ‖c • toLp 2 x‖ = _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ c by unfold c; positivity)]
        exact div_mul_cancel₀ _ xn
      obtain ⟨V,hv⟩ := transit _ _ h
      rw [← measure_preimage_mul_right mu V {U | act U x ∈ s}]
      apply measure_mono
      intro U hu
      change act (U*V) x ∈ s at hu
      change act U y ∈ s
      rw [← hv]
      have eq : act U (act V (c • x)) = c • act (U*V) x := by
        unfold act
        rw [mulVec_mulVec,mulVec_smul]
        rfl
      rw [eq]
      exact cone _ hu c

def headE (k : ℕ) (x : Vec m) := energy (firstCoordinates k x)
def tilt (k : ℕ) (u : ℝ) (i : Fin m) :=
  if i.val < k then u / (2*(1+u)) else -u / (2*(1-u))
def score (k : ℕ) (u : ℝ) (x : Vec m) := ∑ i, tilt k u i * (x i)^2
lemma scoreEq (k : ℕ) (u : ℝ) (x : Vec m) (hu : u^2 < 1) :
    score k u x = u*(2*headE k x - (1+u)*energy x) / (2*(1-u^2)) := by
  have a : 0 < 1+u := by nlinarith [sq_nonneg (1+u)]
  have b : 0 < 1-u := by nlinarith [sq_nonneg (1-u)]
  have c : 0 < 1-u^2 := by linarith
  unfold score headE energy firstCoordinates
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold tilt
  split <;> field_simp <;> ring

lemma scoreInt (n m : ℕ) (hm : m = 2*n + 2*n) (u : ℝ) (hu : u^2 < 1) :
    (∫ x, exp (score (2*n) u x) ∂law m) = exp (n * log (1-u^2)) := by
  have a : 0 < 1+u := by nlinarith [sq_nonneg (1+u)]
  have b : 0 < 1-u := by nlinarith [sq_nonneg (1-u)]
  have ha : 1-2*(u/(2*(1+u))) = (1+u)⁻¹ := by field_simp; ring
  have hb : 1-2*(-u/(2*(1-u))) = (1-u)⁻¹ := by field_simp; ring
  have ht (i : Fin m) : 0 < 1-2*tilt (2*n) u i := by
    unfold tilt
    split
    · rw [ha]; positivity
    · rw [hb]; positivity
  simp only [score,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i : Fin m => fun z : ℝ => exp (tilt (2*n) u i * z^2))]
  simp_rw [oneSquare _ (ht _)]
  rw [← Real.exp_sum]
  congr 1
  subst m
  rw [Fin.sum_univ_add]
  have l (i : Fin (2*n)) : tilt (2*n) u (Fin.castAdd (2*n) i) = u/(2*(1+u)) :=
    if_pos i.isLt
  have r (i : Fin (2*n)) : tilt (2*n) u (Fin.natAdd (2*n) i) = -u/(2*(1-u)) :=
    if_neg (by simp)
  simp only [l,r,ha,hb,log_inv,neg_neg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show 1-u^2 = (1+u)*(1-u) by ring,Real.log_mul a.ne' b.ne']
  push_cast
  ring

lemma bad (n : ℕ) (u : ℝ) (hu : u^2 < 1) :
    law (4*n) {z | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)} ≤
      ENNReal.ofReal (exp (-(n:ℝ) * u^2)) := by
  let f := fun z : Vec (4*n) => exp (score (2*n) u z)
  have hi : Integrable f (law (4*n)) := by
    by_contra h
    exact (exp_pos _).ne' ((scoreInt n (4*n) (by omega) u hu).symm.trans (integral_undef h))
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => (exp_pos (score (2*n) u z)).le) hi 1
  rw [one_mul,scoreInt n _ (by omega) u hu] at h
  have sub : {z : Vec (4*n) | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)} ⊆ {z | 1 ≤ f z} := by
    intro z hz
    apply Real.one_le_exp
    rw [scoreEq _ _ _ hu]
    exact div_nonneg hz (by linarith)
  refine (measure_mono sub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law (4*n)) {z | 1 ≤ f z})]
  apply ENNReal.ofReal_le_ofReal
  apply h.trans
  rw [Real.exp_le_exp]
  have e := Real.log_le_sub_one_of_pos (show 0 < 1-u^2 by linarith)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma contE : Continuous (energy (n:=m)) := by unfold energy; fun_prop
lemma contH (k : ℕ) : Continuous (headE (m:=m) k) := by
  apply contE.comp
  apply continuous_pi
  intro i
  unfold firstCoordinates
  split
  · exact continuous_apply i
  · exact continuous_const
lemma scaleE (c : ℝ) (z : Vec m) : energy (c • z) = c^2 * energy z := by
  simp [energy,Pi.smul_apply,mul_pow,Finset.mul_sum]
lemma scaleH (k : ℕ) (c : ℝ) (z : Vec m) : headE k (c • z) = c^2 * headE k z := by
  have e : firstCoordinates k (c • z) = c • firstCoordinates k z := by
    ext i
    simp [firstCoordinates,mul_ite]
  unfold headE
  rw [e,scaleE]
lemma projE (U : Rot m) (k : ℕ) (X : Vec m) :
    vectorSquare (halfProjection U k X) = headE k (act U X) := by
  unfold headE
  rw [energyV]
  exact isoV (star U) _
lemma onCone (n : ℕ) (mu : Measure (Rot (4*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (X : Vec (4*n)) (hX : X ≠ 0) (u : ℝ) (hu : u^2 < 1) :
    mu {U | 0 ≤ u*(2*vectorSquare (halfProjection U (2*n) X) - (1+u)*vectorSquare X)} ≤
      ENNReal.ofReal (exp (-(n:ℝ) * u^2)) := by
  let s := {z : Vec (4*n) | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)}
  have ms : MeasurableSet s :=
    measurableSet_le measurable_const (measurable_const.mul
      ((measurable_const.mul (contH _).measurable).sub (measurable_const.mul contE.measurable)))
  have h : ∀ z ∈ s, ∀ c : ℝ, c • z ∈ s := by
    intro z hz c
    change 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z) at hz
    change 0 ≤ u*(2*headE (2*n) (c • z) - (1+u)*energy (c • z))
    rw [scaleH,scaleE]
    linarith only [mul_nonneg (sq_nonneg c) hz]
  refine le_trans (measure_mono ?_) ((transfer mu X hX s ms h).trans (bad n u hu))
  intro U hU
  change 0 ≤ u*(2*headE (2*n) (act U X) - (1+u)*energy (act U X))
  rw [energyV,isoV,← projE]
  exact hU

def dev (n : ℕ) (X : Vec (4*n)) (r : ℝ) :=
  {U : Rot (4*n) | r * vectorSquare X <
    |2 * vectorSquare (halfProjection U (2*n) X) - vectorSquare X|}

lemma devBound (n : ℕ) (mu : Measure (Rot (4*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (X : Vec (4*n)) (r : ℝ) (hr : 0 ≤ r) (hu : r^2 < 1) :
    mu (dev n X r) ≤ ENNReal.ofReal (2 * exp (-(n:ℝ) * r^2)) := by
  by_cases h : X = 0
  · have e : dev n X r = ∅ := by
      subst X
      ext U
      have hz : firstCoordinates (2*n) (0 : Vec (4*n)) = 0 := by ext; simp [firstCoordinates]
      simp [dev,halfProjection,hz,vectorSquare]
    rw [e,measure_empty]; exact bot_le
  have a := onCone n mu X h r hu
  have b := onCone n mu X h (-r) (by rwa [neg_sq])
  rw [neg_sq] at b
  rw [two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add a b))
  intro U he
  change r * vectorSquare X < |2 * vectorSquare (halfProjection U (2*n) X) - vectorSquare X| at he
  simp only [Set.mem_union,Set.mem_setOf_eq]
  rcases lt_abs.mp he with h1|h1
  · left; exact mul_nonneg hr (by linarith)
  · right; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

lemma polar (X Y : Vec m) :
    vectorSquare (X+Y) - vectorSquare (X-Y) = 4 * realDot X Y ∧
    vectorSquare (X+Y) + vectorSquare (X-Y) = 2 * (vectorSquare X + vectorSquare Y) := by
  simp only [vectorSquare,realDot,Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  constructor
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma splits (U : Rot m) (k : ℕ) (X Y : Vec m) :
    halfProjection U k (X+Y) = halfProjection U k X + halfProjection U k Y ∧
    halfProjection U k (X-Y) = halfProjection U k X - halfProjection U k Y := by
  have a (x y : Vec m) : firstCoordinates k (x+y) = firstCoordinates k x + firstCoordinates k y := by
    ext i; simp [firstCoordinates]; split <;> simp
  have b (x y : Vec m) : firstCoordinates k (x-y) = firstCoordinates k x - firstCoordinates k y := by
    ext i; simp [firstCoordinates]; split <;> simp
  simp only [halfProjection,mulVec_add,mulVec_sub,a,b,and_self]

def err (n : ℕ) (X Y : Vec (4*n)) (r : ℝ) := dev n (X+Y) r ∪ dev n (X-Y) r
lemma errProb (n : ℕ) (hn : 0 < n) (X Y : Vec (4*n)) (mu : Measure (Rot (4*n)))
    [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (x : ℝ) (hx : 0 ≤ x) (hxmax : x ≤ (n:ℝ)/2) :
    mu (err n X Y (√(x/n))) ≤ ENNReal.ofReal (4 * exp (-x)) := by
  have h : (0:ℝ) < n := by positivity
  have a := Real.sq_sqrt (show 0 ≤ x / n by positivity)
  have b : (√(x/n))^2 < 1 := by rw [a,div_lt_iff₀ h]; linarith
  refine (measure_union_le _ _).trans ((add_le_add (devBound n mu (X+Y) _ (sqrt_nonneg _) b)
    (devBound n mu (X-Y) _ (sqrt_nonneg _) b)).trans_eq ?_)
  rw [a,neg_mul,mul_div_cancel₀ _ h.ne',← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma good (n : ℕ) (X Y : Vec (4*n)) (r : ℝ) (U : Rot (4*n)) (h : U ∉ err n X Y r) :
    |2*realDot (halfProjection U (2*n) X) (halfProjection U (2*n) Y) - realDot X Y| ≤
      r * (vectorSquare X + vectorSquare Y) / 2 := by
  have a := polar X Y
  have b := polar (halfProjection U (2*n) X) (halfProjection U (2*n) Y)
  simp only [err,dev,Set.mem_union,Set.mem_setOf_eq,not_or,not_lt,abs_le,
    (splits U (2*n) X Y).1,(splits U (2*n) X Y).2] at h
  rw [abs_le]
  constructor <;> linarith only [h.1.1,h.1.2,h.2.1,h.2.2,a.1,b.1,congrArg (fun z : ℝ => r*z) a.2]

lemma haarExists [Nonempty (Fin m)] :
    ∃ mu : Measure (Rot m), IsProbabilityMeasure mu ∧ Measure.IsMulLeftInvariant mu := by
  have hc : IsCompact (unitary (Matrix (Fin m) (Fin m) ℝ) : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    refine (isCompact_closedBall (0 : Matrix (Fin m) (Fin m) ℝ) 1).of_isClosed_subset isClosed_unitary ?_
    intro A h
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary h]
  letI : CompactSpace (Rot m) := isCompact_iff_compactSpace.mp hc
  let K : TopologicalSpace.PositiveCompacts (Rot m) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.haarMeasure K,⟨Measure.haarMeasure_self (K₀:=K)⟩,inferInstance⟩

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Pair (m : ℕ) := Vec m × Vec m
def both (f : Euc m ≃ₗᵢ[ℝ] Euc m) (z : Pair m) : Pair m :=
  ((f (toLp 2 z.1)).ofLp,(f (toLp 2 z.2)).ofLp)
lemma cBoth (f : Euc m ≃ₗᵢ[ℝ] Euc m) : Continuous (both f) := by
  have a := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).comp
    (f.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)))
  exact (a.comp continuous_fst).prodMk (a.comp continuous_snd)
lemma reflectBoth (f : Euc m ≃ₗᵢ[ℝ] Euc m) (h : Function.Involutive f) :
    ∃ U : Rot m, both f = transposeRotation U := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let U : Rot m := ⟨_,f.toMatrix_mem_unitaryGroup b b⟩
  have rep (z : Euc m) : ⇑(b.toBasis.repr z) = z.ofLp := by
    funext j
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  have a (x : Vec m) : act U x = (f (toLp 2 x)).ofLp := by
    have r := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap (toLp 2 x)
    rw [rep,rep] at r
    exact r
  have d (x : Vec m) : act U (act U x) = x := by
    rw [a,a,WithLp.toLp_ofLp,h _,WithLp.ofLp_toLp]
  have e (x : Vec m) : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ *ᵥ x = act U x := by
    let M := (U : Matrix (Fin m) (Fin m) ℝ)
    have mm : Mᵀ * M = 1 := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact U.property.1
    calc
      _ = Mᵀ *ᵥ act U (act U x) := by rw [d]
      _ = act U x := by change Mᵀ *ᵥ M *ᵥ act U x = _; rw [mulVec_mulVec,mm,one_mulVec]
  refine ⟨U,?_⟩
  funext z
  exact Prod.ext (a _).symm ((a _).symm.trans (e _).symm)

lemma simultaneous (ν : Measure (Pair m))
    (hinv : ∀ U : Rot m, ν.map (transposeRotation U) = ν)
    (U : Rot m) : ν.map (fun z => (act U z.1,act U z.2)) = ν := by
  change ν.map (both (ortho U)) = ν
  obtain ⟨l,hlen,e⟩ := (ortho U).reflections_generate_dim
  rw [e]
  clear e hlen
  induction l with
  | nil => exact Measure.map_id
  | cons v l ih =>
    let f := (ℝ ∙ v)ᗮ.reflection
    let g := (l.map fun w => (ℝ ∙ w)ᗮ.reflection).prod
    obtain ⟨V,hv⟩ := reflectBoth f (Submodule.reflection_involutive _)
    change ν.map (both f ∘ both g) = ν
    rw [← Measure.map_map (cBoth f).measurable (cBoth g).measurable]
    change ν.map (both g) = ν at ih
    rw [ih,hv,hinv]

lemma transferPair (mu : Measure (Rot m)) [IsProbabilityMeasure mu]
    (ν : Measure (Pair m)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : Rot m, ν.map (transposeRotation U) = ν)
    (s : Set (Pair m)) (hs : MeasurableSet s) (b : ℝ≥0∞)
    (hb : ∀ᵐ z ∂ν, mu {U | (act U z.1,act U z.2) ∈ s} ≤ b) :
    ν s ≤ b := by
  let e := {z : Rot m × Pair m | (act z.1 z.2.1,act z.1 z.2.2) ∈ s}
  have he : MeasurableSet e := ((actCont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (actCont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).measurable hs
  have eq (U : Rot m) : ν (Prod.mk U ⁻¹' e) = ν s := by
    have c : Continuous (fun z : Pair m => (act U z.1,act U z.2)) := cBoth (ortho U)
    exact (Measure.map_apply c.measurable hs).symm.trans (congrArg (fun a => a s) (simultaneous ν hinv U))
  have a : mu.prod ν e = ν s := by
    rw [Measure.prod_apply he]
    simp_rw [eq]
    simp
  rw [← a,Measure.prod_apply_symm he]
  exact (lintegral_mono_ae (g:=fun _ => b) hb).trans (by simp)

lemma aePos (n : ℕ) (hn : 0 < n) (q : Pair (4*n) → ℝ≥0∞) :
    ∀ᵐ z ∂pairDensityLaw n q, 0 < vectorSquare z.1 ∧ 0 < vectorSquare z.2 := by
  letI : Nonempty (Fin (4*n)) := ⟨⟨0,by omega⟩⟩
  have a (X : Vec (4*n)) (h : X ≠ 0) : 0 < vectorSquare X := by
    have h0 : toLp 2 X ≠ 0 := fun e => h (congrArg ofLp e)
    have b := sq_pos_of_pos (norm_pos_iff.mpr h0)
    rw [EuclideanSpace.norm_sq_eq] at b
    exact b
  apply (withDensity_absolutelyContinuous volume q).ae_le
  rw [Measure.volume_eq_prod]
  have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (Pair (4*n))), z.1 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine measure_mono_null (t:=({0} : Set (Vec (4*n))) ×ˢ Set.univ) (fun z hz => ⟨hz,trivial⟩) ?_
    simp [Measure.prod_prod]
  have h2 : ∀ᵐ z ∂(volume.prod volume : Measure (Pair (4*n))), z.2 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine measure_mono_null (t:=Set.univ ×ˢ ({0} : Set (Vec (4*n)))) (fun z hz => ⟨trivial,hz⟩) ?_
    simp [Measure.prod_prod]
  filter_upwards [h1,h2] with z u v
  exact ⟨a _ u,a _ v⟩

def fstH (n : ℕ) (x : Vec (4*n)) := firstCoordinates (2*n) x
def sndH (n : ℕ) (x : Vec (4*n)) := x - fstH n x
lemma splitDot (n : ℕ) (x y : Vec (4*n)) :
    realDot (sndH n x) (sndH n y) =
    realDot x y - realDot (fstH n x) (fstH n y) := by
  unfold realDot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sndH,fstH,Pi.sub_apply,firstCoordinates]
  split <;> simp
lemma splitE (n : ℕ) (x : Vec (4*n)) :
    vectorSquare (sndH n x) = vectorSquare x - vectorSquare (fstH n x) := by
  simpa only [self] using splitDot n x x
lemma firstDot (n : ℕ) (U : Rot (4*n)) (x y : Vec (4*n)) :
    realDot (halfProjection U (2*n) x) (halfProjection U (2*n) y) =
      realDot (fstH n (act U x)) (fstH n (act U y)) := isoDot (star U) _ _
lemma firstE (n : ℕ) (U : Rot (4*n)) (x : Vec (4*n)) :
    vectorSquare (halfProjection U (2*n) x) = vectorSquare (fstH n (act U x)) :=
  isoV (star U) _

lemma ratioGood (n : ℕ) (U : Rot (4*n)) (x : Vec (4*n)) (hx : 0 < vectorSquare x)
    (r t : ℝ) (ht : 0 < t) (ht' : t ≤ 0.225) (hrt : r ≤ 1.42*t)
    (h : U ∉ dev n x r) :
    vectorSquare (sndH n (act U x)) < (1+5*t)*vectorSquare (fstH n (act U x)) ∧
    (1-4*t)*vectorSquare (fstH n (act U x)) < vectorSquare (sndH n (act U x)) := by
  have a : |2 * vectorSquare (halfProjection U (2*n) x) - vectorSquare x| ≤
      r * vectorSquare x := le_of_not_gt h
  rw [firstE] at a
  have l := abs_le.mp (a.trans (mul_le_mul_of_nonneg_right hrt hx.le))
  rw [splitE,isoV]
  let A := vectorSquare (fstH n (act U x))
  let B := vectorSquare x
  have v : 0 < t*B := mul_pos ht hx
  have b : 0.68*B ≤ 2*A := by
    dsimp [A,B]
    linarith [l.1,mul_le_mul_of_nonneg_right ht' hx.le]
  have low : 0.68*t*B ≤ 2*t*A := by linarith only [mul_le_mul_of_nonneg_left b ht.le]
  change B-A < (1+5*t)*A ∧ (1-4*t)*A < B-A
  change -(1.42*t*B) ≤ 2*A-B ∧ 2*A-B ≤ 1.42*t*B at l
  have hi := mul_le_mul_of_nonneg_left l.2 ht.le
  constructor
  · linarith
  · have z := mul_le_mul_of_nonneg_left (show 2*A ≤ B+1.42*t*B by linarith) (show 0 ≤ 1-2*t by linarith)
    linarith only [z,v,mul_nonneg ht.le v.le]

lemma energyLo (n : ℕ) (U : Rot (4*n)) (x : Vec (4*n)) (r : ℝ)
    (hr : r ≤ 0.32) (h : U ∉ dev n x r) :
    0.68 * vectorSquare x ≤ 2 * vectorSquare (halfProjection U (2*n) x) := by
  have a : |2 * vectorSquare (halfProjection U (2*n) x) - vectorSquare x| ≤
      r * vectorSquare x := le_of_not_gt h
  have b : 0 ≤ vectorSquare x := by unfold vectorSquare; positivity
  linarith [(abs_le.mp a).1,mul_le_mul_of_nonneg_right hr b]

lemma correlation (n : ℕ) (U : Rot (4*n)) (x y : Vec (4*n))
    (hxy : 0 < vectorSquare x + vectorSquare y)
    (r t : ℝ) (ht : 0 < t) (ht' : t ≤ 0.225) (hrt : r ≤ 1.42*t)
    (h : U ∉ err n x y r) :
    realDot (fstH n (act U x)) (fstH n (act U y)) -
      (9/2:ℝ)*t*(vectorSquare (fstH n (act U x))+vectorSquare (fstH n (act U y))) <
    realDot (sndH n (act U x)) (sndH n (act U y)) := by
  rw [splitDot,isoDot,← firstDot,← firstE,← firstE]
  have hr : r ≤ 0.32 := by linarith
  have a := energyLo n U (x+y) r hr (fun e => h (Or.inl e))
  have b := energyLo n U (x-y) r hr (fun e => h (Or.inr e))
  rw [(splits U (2*n) x y).1] at a
  rw [(splits U (2*n) x y).2] at b
  have w : 0.68 * (vectorSquare x + vectorSquare y) ≤
      2*(vectorSquare (halfProjection U (2*n) x)+vectorSquare (halfProjection U (2*n) y)) := by
    linarith only [a,b,(polar x y).2,(polar (halfProjection U (2*n) x) (halfProjection U (2*n) y)).2]
  linarith only [(abs_le.mp (good n x y r U h)).2,mul_le_mul_of_nonneg_left w ht.le,
    mul_le_mul_of_nonneg_right hrt hxy.le,mul_pos ht hxy]

lemma cFirst (n : ℕ) : Continuous (fstH n) := by
  apply continuous_pi
  intro i
  unfold fstH firstCoordinates
  split
  · exact continuous_apply i
  · exact continuous_const
lemma cSnd (n : ℕ) : Continuous (sndH n) := continuous_id.sub (cFirst n)
lemma cV : Continuous (vectorSquare (K:=ℝ) (m:=m)) := by unfold vectorSquare; fun_prop
lemma cD {α : Type} [TopologicalSpace α] {f g : α → Vec m} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => realDot (f x) (g x)) := by unfold realDot; fun_prop

lemma eight (x : ℝ) : ENNReal.ofReal (4*exp (-x)) ≤ ENNReal.ofReal (8*exp (-x)) :=
  ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-x)])

end ChiProof
open ChiProof QAlgorithms.Papers.Independent.Intake100.P61
set_option maxHeartbeats 800000

theorem solution
    (n : ℕ) (hn : 0 < n)
    (q : ((Fin (4 * n) → ℝ) × (Fin (4 * n) → ℝ)) → ℝ≥0∞)
    (hq : Measurable q) [IsProbabilityMeasure (pairDensityLaw n q)]
    (hinv : ∀ O : Matrix.unitaryGroup (Fin (4 * n)) ℝ,
      Measure.map (transposeRotation O) (pairDensityLaw n q) = pairDensityLaw n q)
    (epsilon : ℝ) (heps : 0 < epsilon) (heps1 : epsilon < 1)
    (hregime : Real.log (2 / epsilon) / (2 * n) ≤ 0.05) :
    let law := pairDensityLaw n q
    let t := Real.sqrt (Real.log (2 / epsilon) / (2 * n))
    let first := fun v : Fin (4 * n) → ℝ => firstCoordinates (2 * n) v
    let second := fun v : Fin (4 * n) → ℝ => v - first v
    law {v | vectorSquare (second v.1) ≥ (1 + 5 * t) * vectorSquare (first v.1)} ≤
      ENNReal.ofReal epsilon ∧
    law {v | vectorSquare (second v.2) ≥ (1 + 5 * t) * vectorSquare (first v.2)} ≤
      ENNReal.ofReal epsilon ∧
    law {v | realDot (second v.1) (second v.2) ≤ realDot (first v.1) (first v.2) -
      (9 / 2 : ℝ) * t * (vectorSquare (first v.1) + vectorSquare (first v.2))} ≤
      ENNReal.ofReal (2 * epsilon) ∧
    law {v | vectorSquare (second v.1) ≤ (1 - 4 * t) * vectorSquare (first v.1)} ≤
      ENNReal.ofReal epsilon ∧
    law {v | vectorSquare (second v.2) ≤ (1 - 4 * t) * vectorSquare (first v.2)} ≤
      ENNReal.ofReal epsilon := by
  let x := log (2/epsilon)
  have hx : 0 < x := log_pos (by rw [lt_div_iff₀ heps]; linarith)
  have hn' : (0:ℝ) < n := by positivity
  let r := √(x/n)
  let t := √(x/(2*n))
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have ts : t^2 = x/(2*n) := Real.sq_sqrt (by positivity)
  have rs : r^2 = x/n := Real.sq_sqrt (by positivity)
  have rt : r^2 = 2*t^2 := by rw [ts,rs]; field_simp
  have tt : t ≤ 0.225 := by
    change x/(2*n) ≤ 0.05 at hregime
    nlinarith
  have rr : r ≤ 1.42*t := by nlinarith
  have hh : r^2 < 1 := by nlinarith
  have e : 2*exp (-(n:ℝ)*r^2) = epsilon := by
    rw [rs,neg_mul,mul_div_cancel₀ _ hn'.ne',exp_neg,exp_log (by positivity)]
    field_simp
  letI : Nonempty (Fin (4*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨mu,hm,hl⟩ := haarExists (m:=4*n)
  have d (X : Vec (4*n)) : mu (dev n X r) ≤ ENNReal.ofReal epsilon := by
    have a := devBound n mu X r hr.le hh
    rwa [e] at a
  let ν := pairDensityLaw n q
  let D := {v : Vec (4*n) | vectorSquare (sndH n v) ≥ (1+5*t)*vectorSquare (fstH n v) ∨
    vectorSquare (sndH n v) ≤ (1-4*t)*vectorSquare (fstH n v)}
  have md : MeasurableSet D := by
    have a := (cV.comp (cFirst n)).measurable
    have b := (cV.comp (cSnd n)).measurable
    exact (measurableSet_le (measurable_const.mul a) b).union
      (measurableSet_le b (measurable_const.mul a))
  have one (X : Vec (4*n)) (hX : 0 < vectorSquare X) :
      mu {U | act U X ∈ D} ≤ ENNReal.ofReal epsilon := by
    apply le_trans _ (d X)
    apply measure_mono
    intro U hu
    by_contra he
    have a := ratioGood n U X hX r t ht tt rr he
    exact Or.elim hu a.1.not_ge a.2.not_ge
  have fst : ν {v | v.1 ∈ D} ≤ ENNReal.ofReal epsilon := by
    apply transferPair mu ν hinv _ (measurable_fst md)
    filter_upwards [aePos n hn q] with z hz
    exact one z.1 hz.1
  have snd : ν {v | v.2 ∈ D} ≤ ENNReal.ofReal epsilon := by
    apply transferPair mu ν hinv _ (measurable_snd md)
    filter_upwards [aePos n hn q] with z hz
    exact one z.2 hz.2
  refine ⟨(measure_mono (fun _ h => Or.inl h)).trans fst,
    (measure_mono (fun _ h => Or.inl h)).trans snd,?_,
    (measure_mono (fun _ h => Or.inr h)).trans fst,(measure_mono (fun _ h => Or.inr h)).trans snd⟩
  let s := {z : Pair (4*n) | realDot (sndH n z.1) (sndH n z.2) ≤
    realDot (fstH n z.1) (fstH n z.2) - (9/2:ℝ)*t*
    (vectorSquare (fstH n z.1)+vectorSquare (fstH n z.2))}
  have ms : MeasurableSet s := by
    have f : Continuous (fun z : Pair (4*n) => fstH n z.1) := (cFirst n).comp continuous_fst
    have g : Continuous (fun z : Pair (4*n) => fstH n z.2) := (cFirst n).comp continuous_snd
    exact measurableSet_le (cD ((cSnd n).comp continuous_fst) ((cSnd n).comp continuous_snd)).measurable
      ((cD f g).sub (continuous_const.mul ((cV.comp f).add (cV.comp g)))).measurable
  apply transferPair mu ν hinv s ms
  filter_upwards [aePos n hn q] with z hz
  have b : mu (err n z.1 z.2 r) ≤ ENNReal.ofReal (2*epsilon) := by
    rw [two_mul,ENNReal.ofReal_add heps.le heps.le]
    exact (measure_union_le _ _).trans (add_le_add (d _) (d _))
  apply le_trans _ b
  apply measure_mono
  intro U h
  by_contra h'
  exact (correlation n U z.1 z.2 (add_pos hz.1 hz.2) r t ht tt rr h').not_ge h

end
