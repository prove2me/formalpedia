-- Prove2me | solution 1 for SelectionBiasReg.theorem_E_7
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:27:04.638393+00:00
-- url     : https://prove2.me/submissions/2d6b20c8-c898-4a62-91a7-19e041c83e58

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory SelectionBiasReg
open scoped Topology

private lemma unifLaw_isProb : IsProbabilityMeasure unifLaw := by
  refine ⟨?_⟩
  rw [unifLaw, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

private lemma unifLaw_indicator_integral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u, (if u ≤ c then (1 : ℝ) else 0) ∂unifLaw = c := by
  have hind : (fun u : ℝ => if u ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ => (1 : ℝ)) := by
    ext u; simp [Set.indicator_apply]
  rw [hind, unifLaw, setIntegral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 1 = Set.Ioo 0 1 := by
      ext u; simp; intro _ h; exact h.le
    rw [hinter, Real.volume_Ioo]
    norm_num
  · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_le_of_lt h2 hc_lt⟩, h2⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]

private lemma measurable_ipwD {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : Rd d → ℝ → ℝ) (hs : IsSelector s) (β : Rd d)
    {X : Ω → Rd d} (hX : Measurable X) {ξ U : Ω → ℝ} (hξ : Measurable ξ) (hU : Measurable U) :
    Measurable (ipwD s β X ξ U) := by
  have hY : Measurable (ipwY β X ξ) := (hX.inner measurable_const).add hξ
  have hsXY : Measurable (fun ω => s (X ω) (ipwY β X ξ ω)) :=
    hs.1.comp (hX.prodMk hY)
  have hset : MeasurableSet {ω | U ω ≤ s (X ω) (ipwY β X ξ ω)} :=
    measurableSet_le hU hsXY
  exact Measurable.ite hset measurable_const measurable_const

private lemma integral_ipwD_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ)
    (s : Rd d → ℝ → ℝ) (β : Rd d) (hdraw : IPWDraw P X ξ U) (hs : IsSelector s)
    (g : Rd d × ℝ → ℝ) (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (X ω, ξ ω)) P) :
    ∫ ω, ipwD s β X ξ U ω * g (X ω, ξ ω) ∂P =
      ∫ ω, s (X ω) (ipwY β X ξ ω) * g (X ω, ξ ω) ∂P := by
  have : IsProbabilityMeasure unifLaw := unifLaw_isProb
  let Z : Ω → Rd d × ℝ := fun ω => (X ω, ξ ω)
  have hZ : Measurable Z := hdraw.measurable_X.prodMk hdraw.measurable_ξ
  let μZ : Measure (Rd d × ℝ) := P.map Z
  have : IsProbabilityMeasure μZ := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have h_prod : P.map (fun ω => (Z ω, U ω)) = μZ.prod unifLaw := by
    rw [hdraw.indep_U.map_prod_eq_prod_map_map hZ.aemeasurable hdraw.measurable_U.aemeasurable, hdraw.law_U]
  let φ : (Rd d × ℝ) × ℝ → ℝ :=
    fun q => (if q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2) then 1 else 0) * g q.1
  have hφ_meas : Measurable φ := by
    have h1 : Measurable (fun q : (Rd d × ℝ) × ℝ => s q.1.1 (inner ℝ q.1.1 β + q.1.2)) :=
      hs.1.comp (measurable_fst.fst.prodMk ((measurable_fst.fst.inner measurable_const).add measurable_fst.snd))
    have hset : MeasurableSet {q : (Rd d × ℝ) × ℝ | q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2)} :=
      measurableSet_le measurable_snd h1
    exact (Measurable.ite hset measurable_const measurable_const).mul (hg_meas.comp measurable_fst)
  have hg_μZ : Integrable g μZ :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hZ.aemeasurable).mpr hg_int
  have hφ_int : Integrable φ (μZ.prod unifLaw) := by
    refine Integrable.mono' (hg_μZ.norm.comp_fst (ν := unifLaw)) hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    simp only [φ, Real.norm_eq_abs, abs_mul]
    have h01 : |(if q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    simpa [one_mul] using mul_le_mul_of_nonneg_right h01 (abs_nonneg (g q.1))
  have hLHS : ∫ ω, ipwD s β X ξ U ω * g (X ω, ξ ω) ∂P = ∫ q, φ q ∂(μZ.prod unifLaw) := by
    rw [← h_prod, integral_map (hZ.prodMk hdraw.measurable_U).aemeasurable hφ_meas.aestronglyMeasurable]
    rfl
  rw [hLHS, integral_prod _ hφ_int]
  have h_inner : ∀ p : Rd d × ℝ,
      ∫ u, φ (p, u) ∂unifLaw = s p.1 (inner ℝ p.1 β + p.2) * g p := by
    intro p
    simp only [φ]
    rw [integral_mul_const]
    have h_s := hs.2 p.1 (inner ℝ p.1 β + p.2)
    rw [unifLaw_indicator_integral h_s.1 h_s.2]
  simp_rw [h_inner]
  have h_rhs_meas : Measurable (fun p : Rd d × ℝ => s p.1 (inner ℝ p.1 β + p.2) * g p) :=
    (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd))).mul hg_meas
  rw [integral_map hZ.aemeasurable h_rhs_meas.aestronglyMeasurable]
  simp only [Z, ipwY]

private lemma rd_coord_abs_le_norm {d : ℕ} (x : Rd d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma continuous_matrix_inv_at {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hdet : M.det ≠ 0) :
    ContinuousAt (fun A : Fin d → Fin d → ℝ => fun i j => (Matrix.of A)⁻¹ i j)
      (fun i j => M i j) := by
  have h_eq : (fun A : Fin d → Fin d → ℝ => fun i j => (Matrix.of A)⁻¹ i j) =
      (fun A : Fin d → Fin d → ℝ => fun i j => ((Matrix.of A).det⁻¹ • (Matrix.of A).adjugate) i j) := by
    ext A i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [h_eq]
  have h_of : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A) := continuous_id
  have h_det : Continuous (fun A : Fin d → Fin d → ℝ => (Matrix.of A).det) :=
    h_of.matrix_det
  have h_adj : Continuous (fun A : Fin d → Fin d → ℝ => (Matrix.of A).adjugate) :=
    h_of.matrix_adjugate
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact ((h_det.continuousAt.inv₀ hdet)).mul ((h_adj.matrix_elem i j).continuousAt)

private lemma charFun_multivariateGaussian_map_linear {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (A : Matrix (Fin d) (Fin d) ℝ) (hAsym : Matrix.transpose A = A) :
    (multivariateGaussian (0 : Rd d) B).map (fun z : Rd d => WithLp.toLp 2 (Matrix.mulVec A z.ofLp)) =
      multivariateGaussian 0 (A * B * A) := by
  have hABA : (A * B * A).PosSemidef := by
    have hHerm : (A * B * A).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hAsym' : ∀ a b, A a b = A b a := fun a b => congr_fun (congr_fun hAsym b) a
      have hBsym : ∀ a b, B a b = B b a := fun a b => by
        simpa using congr_fun (congr_fun hB.1.eq b) a
      rw [hAsym' j k, hAsym' l i, hBsym k l]; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    have hvec : star v ⬝ᵥ Matrix.mulVec (A * B * A) v =
        star (Matrix.mulVec A v) ⬝ᵥ Matrix.mulVec B (Matrix.mulVec A v) := by
      simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      nth_rw 1 [← hAsym]
      rw [Matrix.vecMul_transpose]
    rw [hvec]
    exact hB.dotProduct_mulVec_nonneg (Matrix.mulVec A v)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let Llin : Rd d →ₗ[ℝ] Rd d :=
    { toFun := fun z => WithLp.toLp 2 (Matrix.mulVec A z.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }
  let L : Rd d →L[ℝ] Rd d := Llin.toContinuousLinearMap
  have hL_apply : ∀ z : Rd d, L z = WithLp.toLp 2 (Matrix.mulVec A z.ofLp) := fun _ => rfl
  have hinner : ∀ z : Rd d,
      inner ℝ (WithLp.toLp 2 (Matrix.mulVec A z.ofLp)) t =
        inner ℝ z (WithLp.toLp 2 (Matrix.mulVec A t.ofLp)) := by
    intro z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ i, t.ofLp i * Matrix.mulVec A z.ofLp i) = ∑ j, Matrix.mulVec A t.ofLp j * z.ofLp j
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hAij : A i j = A j i := by simpa using congr_fun (congr_fun hAsym j) i
    rw [hAij]; ring
  rw [charFun_apply, charFun_multivariateGaussian hABA t]
  have hmeas_exp : AEStronglyMeasurable (fun x : Rd d => Complex.exp (inner ℝ x t * Complex.I))
      ((multivariateGaussian (0 : Rd d) B).map L) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  change (∫ x, Complex.exp (inner ℝ x t * Complex.I) ∂((multivariateGaussian (0 : Rd d) B).map L)) = _
  rw [integral_map L.continuous.aemeasurable hmeas_exp]
  have h_eq_fn : (fun z : Rd d => Complex.exp (inner ℝ (L z) t * Complex.I)) =
      (fun z : Rd d => Complex.exp (inner ℝ z (L t) * Complex.I)) := by
    ext z; rw [hL_apply, hL_apply, hinner z]
  rw [h_eq_fn, ← charFun_apply, charFun_multivariateGaussian hB (L t)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hquad : (L t).ofLp ⬝ᵥ Matrix.mulVec B (L t).ofLp = t.ofLp ⬝ᵥ Matrix.mulVec (A * B * A) t.ofLp := by
    rw [hL_apply]
    simp only
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    nth_rw 1 [← hAsym]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rw [hquad]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hS : IPWSample P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P (ξ 0))
    (h5 : Assumption5 P (X 0)) (h6 : Assumption6 s α)
    (hX4 : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (betaHatN s β X ξ U n ω - β)) Filter.atTop id
      (fun _ => P)
      (multivariateGaussian 0 ((secondMoment P (X 0))⁻¹ * meatB P s β (X 0) (ξ 0) *
        (secondMoment P (X 0))⁻¹)) := by
  let _ := hX4
  let M : Matrix (Fin d) (Fin d) ℝ := secondMoment P (X 0)
  let B : Matrix (Fin d) (Fin d) ℝ := meatB P s β (X 0) (ξ 0)
  have hα : 0 < α := h6.1
  have hs_lower : ∀ x y, α ≤ s x y := h6.2
  have hs_pos : ∀ x y, 0 < s x y := fun x y => lt_of_lt_of_le hα (hs_lower x y)
  have hs_ne : ∀ x y, s x y ≠ 0 := fun x y => (hs_pos x y).ne'
  -- Basic integrability facts
  have hint_ξ2 : Integrable (fun ω => ξ 0 ω ^ 2) P := by
    simpa [pow_two] using (h4.1.integrable_norm_rpow (by norm_num) (by norm_num) :
      Integrable (fun ω => ‖ξ 0 ω‖ ^ (2 : ℝ)) P)
  have hint_ξ : Integrable (ξ 0) P := h4.1.integrable one_le_two
  have hint_X2 : Integrable (fun ω => ‖X 0 ω‖ ^ 2) P := h5.1
  have hint_X : Integrable (X 0) P := by
    have hmem2 : MemLp (X 0) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hS.draw 0).measurable_X.aestronglyMeasurable).mpr hint_X2
    exact hmem2.integrable one_le_two
  have hint_Xnorm : Integrable (fun ω => ‖X 0 ω‖) P := hint_X.norm
  have hint_ξ2X2 : Integrable (fun ω => ξ 0 ω ^ 2 * ‖X 0 ω‖ ^ 2) P := by
    have hind : IndepFun (fun ω => ξ 0 ω ^ 2) (fun ω => ‖X 0 ω‖ ^ 2) P :=
      (hS.draw 0).indep_X_ξ.symm.comp (measurable_id.pow_const 2) ((measurable_norm).pow_const 2)
    exact hind.integrable_mul hint_ξ2 hint_X2
  -- Measurability of sample components
  have hmeas_X : ∀ k, Measurable (X k) := fun k => (hS.draw k).measurable_X
  have hmeas_ξ : ∀ k, Measurable (ξ k) := fun k => (hS.draw k).measurable_ξ
  have hmeas_U : ∀ k, Measurable (U k) := fun k => (hS.draw k).measurable_U
  have hmeas_Y : ∀ k, Measurable (ipwY β (X k) (ξ k)) := fun k =>
    ((hmeas_X k).inner measurable_const).add (hmeas_ξ k)
  have hmeas_D : ∀ k, Measurable (ipwD s β (X k) (ξ k) (U k)) := fun k =>
    measurable_ipwD s hs β (hmeas_X k) (hmeas_ξ k) (hmeas_U k)
  have hmeas_s : ∀ k, Measurable (fun ω => s (X k ω) (ipwY β (X k) (ξ k) ω)) := fun k =>
    hs.1.comp ((hmeas_X k).prodMk (hmeas_Y k))
  -- Define score vectors V k ω and Gram entries G k ω
  let V : ℕ → Ω → Rd d := fun k ω =>
    (ipwD s β (X k) (ξ k) (U k) ω / s (X k ω) (ipwY β (X k) (ξ k) ω) * ξ k ω) • X k ω
  let G : ℕ → Ω → (Fin d → Fin d → ℝ) := fun k ω i j =>
    (ipwD s β (X k) (ξ k) (U k) ω / s (X k ω) (ipwY β (X k) (ξ k) ω)) * X k ω i * X k ω j
  let gV : Rd d × ℝ × ℝ → Rd d := fun p =>
    ((if p.2.2 ≤ s p.1 (inner ℝ p.1 β + p.2.1) then (1 : ℝ) else 0) /
      s p.1 (inner ℝ p.1 β + p.2.1) * p.2.1) • p.1
  let gG : Rd d × ℝ × ℝ → (Fin d → Fin d → ℝ) := fun p i j =>
    ((if p.2.2 ≤ s p.1 (inner ℝ p.1 β + p.2.1) then (1 : ℝ) else 0) /
      s p.1 (inner ℝ p.1 β + p.2.1)) * p.1 i * p.1 j
  have hgV_meas : Measurable gV := by
    have hY : Measurable (fun p : Rd d × ℝ × ℝ => inner ℝ p.1 β + p.2.1) :=
      (measurable_fst.inner measurable_const).add measurable_snd.fst
    have hs_p : Measurable (fun p : Rd d × ℝ × ℝ => s p.1 (inner ℝ p.1 β + p.2.1)) :=
      hs.1.comp (measurable_fst.prodMk hY)
    have hD_p : Measurable (fun p : Rd d × ℝ × ℝ =>
        if p.2.2 ≤ s p.1 (inner ℝ p.1 β + p.2.1) then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd.snd hs_p) measurable_const measurable_const
    exact ((hD_p.div hs_p).mul measurable_snd.fst).smul measurable_fst
  have hgG_meas : Measurable gG := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    have hY : Measurable (fun p : Rd d × ℝ × ℝ => inner ℝ p.1 β + p.2.1) :=
      (measurable_fst.inner measurable_const).add measurable_snd.fst
    have hs_p : Measurable (fun p : Rd d × ℝ × ℝ => s p.1 (inner ℝ p.1 β + p.2.1)) :=
      hs.1.comp (measurable_fst.prodMk hY)
    have hD_p : Measurable (fun p : Rd d × ℝ × ℝ =>
        if p.2.2 ≤ s p.1 (inner ℝ p.1 β + p.2.1) then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd.snd hs_p) measurable_const measurable_const
    have hcoord : ∀ idx : Fin d, Measurable (fun p : Rd d × ℝ × ℝ => p.1 idx) := fun idx =>
      (measurable_pi_apply idx).comp ((PiLp.continuous_ofLp _ _).measurable.comp measurable_fst)
    exact (((hD_p.div hs_p).mul (hcoord i)).mul (hcoord j))
  have hV_eq : ∀ k ω, V k ω = gV (X k ω, ξ k ω, U k ω) := fun _ _ => rfl
  have hG_eq : ∀ k ω, G k ω = gG (X k ω, ξ k ω, U k ω) := fun _ _ => rfl
  have hG_meas : ∀ k, Measurable (G k) := fun k =>
    hgG_meas.comp ((hmeas_X k).prodMk ((hmeas_ξ k).prodMk (hmeas_U k)))
  have hV_meas : ∀ k, Measurable (V k) := fun k =>
    hgV_meas.comp ((hmeas_X k).prodMk ((hmeas_ξ k).prodMk (hmeas_U k)))
  -- Integrability of G 0 and its expectation = M
  have hG0_int : Integrable (G 0) P := by
    rw [integrable_pi_iff]
    intro i
    rw [integrable_pi_iff]
    intro j
    have hmeas_ij : Measurable (fun ω => G 0 ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hG_meas 0))
    refine Integrable.mono' (hint_X2.const_mul α⁻¹) hmeas_ij.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [G, Real.norm_eq_abs, abs_mul]
    have hD_le : |ipwD s β (X 0) (ξ 0) (U 0) ω| ≤ 1 := by
      simp only [ipwD]; split_ifs <;> norm_num
    have hs_ge : α ≤ s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) := hs_lower _ _
    have hs_p : 0 < s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) := hs_pos _ _
    have hDs : |ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)| ≤ α⁻¹ := by
      rw [abs_div, abs_of_pos hs_p]
      calc |ipwD s β (X 0) (ξ 0) (U 0) ω| / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
          ≤ 1 / α := div_le_div₀ (by norm_num) hD_le hα hs_ge
        _ = α⁻¹ := one_div α
    have hXi := rd_coord_abs_le_norm (X 0 ω) i
    have hXj := rd_coord_abs_le_norm (X 0 ω) j
    calc |ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)| * |X 0 ω i| * |X 0 ω j|
        ≤ α⁻¹ * ‖X 0 ω‖ * ‖X 0 ω‖ := by gcongr
      _ = α⁻¹ * ‖X 0 ω‖ ^ 2 := by ring
  have hG0_exp : P[G 0] = fun i j => M i j := by
    ext i j
    have hi_int : Integrable (fun ω => G 0 ω i) P := (integrable_pi_iff.mp hG0_int) i
    have hj_int : ∀ j', Integrable (fun ω => G 0 ω i j') P := integrable_pi_iff.mp hi_int
    have h1 : (∫ ω, G 0 ω ∂P) i = ∫ ω, G 0 ω i ∂P :=
      eval_integral (integrable_pi_iff.mp hG0_int) i
    have h2 : (∫ ω, G 0 ω i ∂P) j = ∫ ω, G 0 ω i j ∂P :=
      eval_integral hj_int j
    rw [h1, h2]
    let gij : Rd d × ℝ → ℝ := fun p => p.1 i * p.1 j / s p.1 (inner ℝ p.1 β + p.2)
    have hgij_meas : Measurable gij := by
      have hY : Measurable (fun p : Rd d × ℝ => inner ℝ p.1 β + p.2) :=
        (measurable_fst.inner measurable_const).add measurable_snd
      have hs_p : Measurable (fun p : Rd d × ℝ => s p.1 (inner ℝ p.1 β + p.2)) :=
        hs.1.comp (measurable_fst.prodMk hY)
      have hci : Measurable (fun p : Rd d × ℝ => p.1 i) :=
        (measurable_pi_apply i).comp ((PiLp.continuous_ofLp _ _).measurable.comp measurable_fst)
      have hcj : Measurable (fun p : Rd d × ℝ => p.1 j) :=
        (measurable_pi_apply j).comp ((PiLp.continuous_ofLp _ _).measurable.comp measurable_fst)
      exact (hci.mul hcj).div hs_p
    have hgij_int : Integrable (fun ω => gij (X 0 ω, ξ 0 ω)) P := by
      refine Integrable.mono' (hint_X2.const_mul α⁻¹)
        (hgij_meas.comp ((hmeas_X 0).prodMk (hmeas_ξ 0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [gij, Real.norm_eq_abs, abs_div, abs_mul]
      have hs_ge := hs_lower (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      have hs_p := hs_pos (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      dsimp only [ipwY] at hs_ge hs_p
      rw [abs_of_pos hs_p]
      have hXi := rd_coord_abs_le_norm (X 0 ω) i
      have hXj := rd_coord_abs_le_norm (X 0 ω) j
      calc |X 0 ω i| * |X 0 ω j| / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
          ≤ ‖X 0 ω‖ * ‖X 0 ω‖ / α := div_le_div₀ (by positivity) (by gcongr) hα hs_ge
        _ = α⁻¹ * ‖X 0 ω‖ ^ 2 := by ring
    have h_lhs_eq : (fun ω => G 0 ω i j) =
        (fun ω => ipwD s β (X 0) (ξ 0) (U 0) ω * gij (X 0 ω, ξ 0 ω)) := by
      ext ω; simp only [G, gij, ipwY]; ring
    rw [h_lhs_eq, integral_ipwD_mul P (X 0) (ξ 0) (U 0) s β (hS.draw 0) hs gij hgij_meas hgij_int]
    have h_rhs_eq : (fun ω => s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * gij (X 0 ω, ξ 0 ω)) =
        (fun ω => X 0 ω i * X 0 ω j) := by
      ext ω
      simp only [gij, ipwY]
      field_simp [hs_ne (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)]
    rw [h_rhs_eq]
    rfl
  -- SLLN for Mhat
  have hG_indep : Pairwise (fun i j => IndepFun (G i) (G j) P) := by
    have hcomp := hS.indep.comp (fun _ => gG) (fun _ => hgG_meas)
    intro i j hij
    exact hcomp.indepFun hij
  have hG_ident : ∀ i, IdentDistrib (G i) (G 0) P P := fun i =>
    (hS.ident i).comp hgG_meas
  have h_slln := strong_law_ae G hG0_int hG_indep hG_ident
  rw [hG0_exp] at h_slln
  let Mhat : ℕ → Ω → (Fin d → Fin d → ℝ) := fun n ω i j =>
    gramHat s n (sampleX X n ω) (sampleY β X ξ n ω) (sampleD s β X ξ U n ω) i j
  have hMhat_eq : ∀ n ω, Mhat n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, G k ω := by
    intro n ω
    ext i j
    simp only [Mhat, gramHat, Matrix.of_apply, sampleX, sampleY, sampleD, G,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => ipwD s β (X k) (ξ k) (U k) ω /
      s (X k ω) (ipwY β (X k) (ξ k) ω) * (X k ω).ofLp i * (X k ω).ofLp j)]
  have hMhat_ae : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => Mhat n ω) Filter.atTop (𝓝 (fun i j => M i j)) := by
    filter_upwards [h_slln] with ω hω
    simpa only [hMhat_eq] using hω
  have hM_det : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp h5.2.isUnit).ne_zero
  let MinvHat : ℕ → Ω → (Fin d → Fin d → ℝ) := fun n ω i j => (Matrix.of (Mhat n ω))⁻¹ i j
  have hMinvHat_ae : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => MinvHat n ω) Filter.atTop (𝓝 (fun i j => M⁻¹ i j)) := by
    filter_upwards [hMhat_ae] with ω hω
    exact (continuous_matrix_inv_at hM_det).tendsto.comp hω
  have hMhat_meas : ∀ n, Measurable (Mhat n) := fun n => by
    have : Mhat n = fun ω => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, G k ω := funext (hMhat_eq n)
    rw [this]
    exact (continuous_const_smul (n : ℝ)⁻¹).measurable.comp (Finset.measurable_sum _ fun k _ => hG_meas k)
  have hMinvHat_meas : ∀ n, Measurable (MinvHat n) := fun n => by
    have h_eq : (fun A : Fin d → Fin d → ℝ => fun i j => (Matrix.of A)⁻¹ i j) =
        (fun A : Fin d → Fin d → ℝ => fun i j => ((Matrix.of A).det⁻¹ • (Matrix.of A).adjugate) i j) := by
      ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hm : Measurable (fun A : Fin d → Fin d → ℝ => fun i j => (Matrix.of A)⁻¹ i j) := by
      rw [h_eq]
      refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hd : Measurable (fun A : Fin d → Fin d → ℝ => (Matrix.of A).det) :=
        (continuous_id : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A)).matrix_det.measurable
      have ha : Measurable (fun A : Fin d → Fin d → ℝ => (Matrix.of A).adjugate i j) :=
        ((continuous_id : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A)).matrix_adjugate.matrix_elem i j).measurable
      exact (hd.inv).mul ha
    exact hm.comp (hMhat_meas n)
  have hMinvHat_inProb : TendstoInMeasure P MinvHat Filter.atTop (fun _ i j => M⁻¹ i j) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hMinvHat_meas n).aestronglyMeasurable) hMinvHat_ae
  -- Meat matrix B is PosSemidef
  have hB_psd : B.PosSemidef := by
    have hHerm : B.IsHermitian := by
      ext i j
      simp only [B, meatB, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      congr 1; ext ω; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    let t : Rd d := WithLp.toLp 2 v
    have h_entry_int : ∀ i j : Fin d,
        Integrable (fun ω => ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) P := by
      intro i j
      have hm : Measurable (fun ω => ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) :=
        (((hmeas_ξ 0).pow_const 2).div (hmeas_s 0)).mul
          ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp _ _).measurable.comp (hmeas_X 0))) |>.mul
          ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp _ _).measurable.comp (hmeas_X 0)))
      refine Integrable.mono' (hint_ξ2X2.const_mul α⁻¹) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_div]
      have hs_ge := hs_lower (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      have hs_p := hs_pos (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      rw [abs_of_pos hs_p]
      have hXi := rd_coord_abs_le_norm (X 0 ω) i
      have hXj := rd_coord_abs_le_norm (X 0 ω) j
      have hsq : |ξ 0 ω ^ 2| = ξ 0 ω ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [hsq]
      calc ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * |X 0 ω i| * |X 0 ω j|
          ≤ ξ 0 ω ^ 2 / α * (‖X 0 ω‖ * ‖X 0 ω‖) := by
            rw [mul_assoc]
            exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hα hs_ge)
              (mul_le_mul hXi hXj (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
        _ = α⁻¹ * (ξ 0 ω ^ 2 * ‖X 0 ω‖ ^ 2) := by ring
    have h_quad_eq : star v ⬝ᵥ Matrix.mulVec B v =
        ∫ ω, ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * (inner ℝ t (X 0 ω)) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, B, meatB, Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      have h_pull : ∀ i : Fin d,
          (∑ j : Fin d, v i * ((∫ ω, ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j ∂P) * v j)) =
            ∫ ω, ∑ j : Fin d, v i * ((ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) * v j) ∂P := by
        intro i
        have h_in : ∀ j : Fin d,
            v i * ((∫ ω, ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j ∂P) * v j) =
              ∫ ω, v i * ((ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) * v j) ∂P := by
          intro j
          rw [← integral_mul_const, ← integral_const_mul]
        simp_rw [h_in]
        rw [← integral_finsetSum _ fun j _ => ((h_entry_int i j).mul_const (v j)).const_mul (v i)]
      simp_rw [h_pull]
      rw [← integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => ((h_entry_int i j).mul_const (v j)).const_mul (v i)]
      congr 1; ext ω
      have ht_inner : inner ℝ t (X 0 ω) = ∑ i : Fin d, v i * X 0 ω i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [ht_inner]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h_quad_eq]
    exact integral_nonneg fun ω => mul_nonneg (div_nonneg (sq_nonneg _) (hs_pos _ _).le) (sq_nonneg _)
  -- Score vector sum S n and its CLT
  let S : ℕ → Ω → Rd d := fun n ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, V k ω
  have hS_clt : TendstoInDistribution S Filter.atTop id (fun _ => P) (multivariateGaussian 0 B) := by
    refine ⟨fun n => ((continuous_const_smul (Real.sqrt n)⁻¹).measurable.comp
      (Finset.measurable_sum _ fun k _ => hV_meas k)).aemeasurable,
      aemeasurable_id, ?_⟩
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    let Z : ℕ → Ω → ℝ := fun k ω => inner ℝ t (V k ω)
    let gZ : Rd d × ℝ × ℝ → ℝ := fun p => inner ℝ t (gV p)
    have hgZ_meas : Measurable gZ := (measurable_const.inner hgV_meas)
    have hZ_eq : ∀ k ω, Z k ω = gZ (X k ω, ξ k ω, U k ω) := fun _ _ => rfl
    have hZ_indep : iIndepFun Z P := by
      have : Z = fun k ω => gZ (X k ω, ξ k ω, U k ω) := by ext k ω; rfl
      rw [this]
      exact hS.indep.comp (fun _ => gZ) (fun _ => hgZ_meas)
    have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k => (hS.ident k).comp hgZ_meas
    have hZ0_meas : Measurable (Z 0) := measurable_const.inner (hV_meas 0)
    have hZ0_memLp : MemLp (Z 0) 2 P := by
      rw [memLp_two_iff_integrable_sq hZ0_meas.aestronglyMeasurable]
      refine Integrable.mono' (hint_ξ2X2.const_mul ((α⁻¹ * ‖t‖) ^ 2))
        (hZ0_meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [Z, V, inner_smul_right]
      have hD_le : |ipwD s β (X 0) (ξ 0) (U 0) ω| ≤ 1 := by
        simp only [ipwD]; split_ifs <;> norm_num
      have hs_ge := hs_lower (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      have hs_p := hs_pos (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
      have hDs : |ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)| ≤ α⁻¹ := by
        rw [abs_div, abs_of_pos hs_p]
        calc |ipwD s β (X 0) (ξ 0) (U 0) ω| / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
            ≤ 1 / α := div_le_div₀ (by norm_num) hD_le hα hs_ge
          _ = α⁻¹ := one_div α
      have hin : |inner ℝ t (X 0 ω)| ≤ ‖t‖ * ‖X 0 ω‖ := abs_real_inner_le_norm t (X 0 ω)
      have habs : |ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * ξ 0 ω * inner ℝ t (X 0 ω)| ≤
          (α⁻¹ * ‖t‖) * (|ξ 0 ω| * ‖X 0 ω‖) := by
        rw [abs_mul, abs_mul]
        calc |ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω)| * |ξ 0 ω| * |inner ℝ t (X 0 ω)|
            ≤ α⁻¹ * |ξ 0 ω| * (‖t‖ * ‖X 0 ω‖) := by gcongr
          _ = (α⁻¹ * ‖t‖) * (|ξ 0 ω| * ‖X 0 ω‖) := by ring
      calc (ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * ξ 0 ω * inner ℝ t (X 0 ω)) ^ 2
          ≤ ((α⁻¹ * ‖t‖) * (|ξ 0 ω| * ‖X 0 ω‖)) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (α⁻¹ * ‖t‖) ^ 2 * (ξ 0 ω ^ 2 * ‖X 0 ω‖ ^ 2) := by
          simp_rw [mul_pow, sq_abs]
    have hZ0_int : Integrable (Z 0) P := hZ0_memLp.integrable one_le_two
    have hZ0_mean : P[Z 0] = 0 := by
      let gz : Rd d × ℝ → ℝ := fun p => p.2 / s p.1 (inner ℝ p.1 β + p.2) * inner ℝ t p.1
      have hgz_meas : Measurable gz := by
        have hY : Measurable (fun p : Rd d × ℝ => inner ℝ p.1 β + p.2) :=
          (measurable_fst.inner measurable_const).add measurable_snd
        have hs_p : Measurable (fun p : Rd d × ℝ => s p.1 (inner ℝ p.1 β + p.2)) :=
          hs.1.comp (measurable_fst.prodMk hY)
        exact (measurable_snd.div hs_p).mul (measurable_const.inner measurable_fst)
      have hgz_int : Integrable (fun ω => gz (X 0 ω, ξ 0 ω)) P := by
        have hint_prod : Integrable (fun ω => |ξ 0 ω| * ‖X 0 ω‖) P := by
          have hind : IndepFun (fun ω => |ξ 0 ω|) (fun ω => ‖X 0 ω‖) P :=
            (hS.draw 0).indep_X_ξ.symm.comp measurable_abs measurable_norm
          exact hind.integrable_mul hint_ξ.abs hint_Xnorm
        refine Integrable.mono' (hint_prod.const_mul (α⁻¹ * ‖t‖))
          (hgz_meas.comp ((hmeas_X 0).prodMk (hmeas_ξ 0))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        simp only [gz, Real.norm_eq_abs, abs_mul, abs_div]
        have hs_ge := hs_lower (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)
        have hs_p := hs_pos (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)
        rw [abs_of_pos hs_p]
        have hin := abs_real_inner_le_norm t (X 0 ω)
        calc |ξ 0 ω| / s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) * |inner ℝ t (X 0 ω)|
            ≤ |ξ 0 ω| / α * (‖t‖ * ‖X 0 ω‖) :=
              mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hα hs_ge) hin (abs_nonneg _) (by positivity)
          _ = α⁻¹ * ‖t‖ * (|ξ 0 ω| * ‖X 0 ω‖) := by ring
      have h_eq : (fun ω => Z 0 ω) = (fun ω => ipwD s β (X 0) (ξ 0) (U 0) ω * gz (X 0 ω, ξ 0 ω)) := by
        ext ω; simp only [Z, V, gz, ipwY, inner_smul_right]; ring
      change ∫ ω, Z 0 ω ∂P = 0
      rw [h_eq, integral_ipwD_mul P (X 0) (ξ 0) (U 0) s β (hS.draw 0) hs gz hgz_meas hgz_int]
      have h_eq2 : (fun ω => s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * gz (X 0 ω, ξ 0 ω)) =
          (fun ω => ξ 0 ω * inner ℝ t (X 0 ω)) := by
        ext ω
        simp only [gz, ipwY]
        field_simp [hs_ne (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)]
      rw [h_eq2]
      have hind_ξ_inner : IndepFun (ξ 0) (fun ω => inner ℝ t (X 0 ω)) P :=
        (hS.draw 0).indep_X_ξ.symm.comp measurable_id (measurable_const.inner measurable_id)
      rw [hind_ξ_inner.integral_fun_mul_eq_mul_integral
        (hmeas_ξ 0).aestronglyMeasurable (measurable_const.inner (hmeas_X 0)).aestronglyMeasurable]
      rw [h4.2.1, zero_mul]
    have hZ0_var : Var[Z 0; P] = t.ofLp ⬝ᵥ Matrix.mulVec B t.ofLp := by
      rw [variance_eq_sub hZ0_memLp, hZ0_mean, zero_pow two_ne_zero, sub_zero]
      let g2 : Rd d × ℝ → ℝ := fun p =>
        (p.2 ^ 2 / s p.1 (inner ℝ p.1 β + p.2) ^ 2) * (inner ℝ t p.1) ^ 2
      have hg2_meas : Measurable g2 := by
        have hY : Measurable (fun p : Rd d × ℝ => inner ℝ p.1 β + p.2) :=
          (measurable_fst.inner measurable_const).add measurable_snd
        have hs_p : Measurable (fun p : Rd d × ℝ => s p.1 (inner ℝ p.1 β + p.2)) :=
          hs.1.comp (measurable_fst.prodMk hY)
        exact ((measurable_snd.pow_const 2).div (hs_p.pow_const 2)).mul ((measurable_const.inner measurable_fst).pow_const 2)
      have hg2_int : Integrable (fun ω => g2 (X 0 ω, ξ 0 ω)) P := by
        refine Integrable.mono' (hint_ξ2X2.const_mul (α⁻¹ ^ 2 * ‖t‖ ^ 2))
          (hg2_meas.comp ((hmeas_X 0).prodMk (hmeas_ξ 0))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only [g2]
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
        have hs_ge := hs_lower (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)
        have hs2 : α ^ 2 ≤ s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) ^ 2 :=
          pow_le_pow_left₀ hα.le hs_ge 2
        have hin2 : (inner ℝ t (X 0 ω)) ^ 2 ≤ ‖t‖ ^ 2 * ‖X 0 ω‖ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm t (X 0 ω)) 2
          simpa [sq_abs, mul_pow] using this
        calc ξ 0 ω ^ 2 / s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) ^ 2 * (inner ℝ t (X 0 ω)) ^ 2
            ≤ ξ 0 ω ^ 2 / α ^ 2 * (‖t‖ ^ 2 * ‖X 0 ω‖ ^ 2) :=
              mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hα) hs2)
                hin2 (sq_nonneg _) (by positivity)
          _ = (α⁻¹ ^ 2 * ‖t‖ ^ 2) * (ξ 0 ω ^ 2 * ‖X 0 ω‖ ^ 2) := by ring
      have h_eq : (fun ω => (Z 0 ω) ^ 2) = (fun ω => ipwD s β (X 0) (ξ 0) (U 0) ω * g2 (X 0 ω, ξ 0 ω)) := by
        ext ω
        simp only [Z, V, g2, ipwY, inner_smul_right]
        have hD2 : (ipwD s β (X 0) (ξ 0) (U 0) ω) ^ 2 = ipwD s β (X 0) (ξ 0) (U 0) ω := by
          simp only [ipwD]; split_ifs <;> norm_num
        calc (ipwD s β (X 0) (ξ 0) (U 0) ω / s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) * ξ 0 ω * inner ℝ t (X 0 ω)) ^ 2
            = (ipwD s β (X 0) (ξ 0) (U 0) ω) ^ 2 * (ξ 0 ω ^ 2 / s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) ^ 2 * (inner ℝ t (X 0 ω)) ^ 2) := by ring
          _ = ipwD s β (X 0) (ξ 0) (U 0) ω * (ξ 0 ω ^ 2 / s (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω) ^ 2 * (inner ℝ t (X 0 ω)) ^ 2) := by rw [hD2]
      change ∫ ω, Z 0 ω ^ 2 ∂P = _
      rw [h_eq, integral_ipwD_mul P (X 0) (ξ 0) (U 0) s β (hS.draw 0) hs g2 hg2_meas hg2_int]
      have h_eq2 : (fun ω => s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * g2 (X 0 ω, ξ 0 ω)) =
          (fun ω => ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * (inner ℝ t (X 0 ω)) ^ 2) := by
        ext ω
        simp only [g2, ipwY]
        field_simp [hs_ne (X 0 ω) (inner ℝ (X 0 ω) β + ξ 0 ω)]
      rw [h_eq2]
      -- Connect integral to t.ofLp ⬝ᵥ B *ᵥ t.ofLp
      have h_entry_int : ∀ i j : Fin d,
          Integrable (fun ω => ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) P := by
        intro i j
        have hm : Measurable (fun ω => ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) :=
          (((hmeas_ξ 0).pow_const 2).div (hmeas_s 0)).mul
            ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp _ _).measurable.comp (hmeas_X 0))) |>.mul
            ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp _ _).measurable.comp (hmeas_X 0)))
        refine Integrable.mono' (hint_ξ2X2.const_mul α⁻¹) hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Real.norm_eq_abs, abs_mul, abs_div]
        have hs_ge := hs_lower (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
        have hs_p := hs_pos (X 0 ω) (ipwY β (X 0) (ξ 0) ω)
        rw [abs_of_pos hs_p, abs_of_nonneg (sq_nonneg _)]
        have hXi := rd_coord_abs_le_norm (X 0 ω) i
        have hXj := rd_coord_abs_le_norm (X 0 ω) j
        calc ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * |X 0 ω i| * |X 0 ω j|
            ≤ ξ 0 ω ^ 2 / α * (‖X 0 ω‖ * ‖X 0 ω‖) := by
              rw [mul_assoc]
              exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hα hs_ge)
                (mul_le_mul hXi hXj (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
          _ = α⁻¹ * (ξ 0 ω ^ 2 * ‖X 0 ω‖ ^ 2) := by ring
      symm
      simp only [dotProduct, Matrix.mulVec, B, meatB, Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      have h_pull : ∀ i : Fin d,
          (∑ j : Fin d, t.ofLp i * ((∫ ω, ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j ∂P) * t.ofLp j)) =
            ∫ ω, ∑ j : Fin d, t.ofLp i * ((ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) * t.ofLp j) ∂P := by
        intro i
        have h_in : ∀ j : Fin d,
            t.ofLp i * ((∫ ω, ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j ∂P) * t.ofLp j) =
              ∫ ω, t.ofLp i * ((ξ 0 ω ^ 2 / s (X 0 ω) (ipwY β (X 0) (ξ 0) ω) * X 0 ω i * X 0 ω j) * t.ofLp j) ∂P := by
          intro j
          rw [← integral_mul_const, ← integral_const_mul]
        simp_rw [h_in]
        rw [← integral_finsetSum _ fun j _ => ((h_entry_int i j).mul_const (t.ofLp j)).const_mul (t.ofLp i)]
      simp_rw [h_pull]
      rw [← integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => ((h_entry_int i j).mul_const (t.ofLp j)).const_mul (t.ofLp i)]
      congr 1; ext ω
      have ht_inner : inner ℝ t (X 0 ω) = ∑ i : Fin d, t.ofLp i * X 0 ω i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [ht_inner]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    let μG := gaussianReal 0 Var[Z 0; P].toNNReal
    have hY_law : HasLaw (id : ℝ → ℝ) μG μG := ⟨aemeasurable_id, Measure.map_id⟩
    have h_clt1 := tendstoInDistribution_inv_sqrt_mul_sum_sub hY_law hZ0_memLp hZ_indep hZ_ident
    have h_eq1 : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, Z k ω - n * P[Z 0])) =
        (fun (n : ℕ) ω => inner ℝ t (S n ω)) := by
      ext n ω
      rw [hZ0_mean, mul_zero, sub_zero]
      simp only [S, Z, inner_smul_right, inner_sum]
    rw [h_eq1] at h_clt1
    have h_cf1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h_clt1.tendsto) 1
    have h_cf_lhs : ∀ n, charFun (P.map (fun ω => inner ℝ t (S n ω))) 1 =
        charFun (P.map (S n)) t := by
      intro n
      have hSn_meas : Measurable (S n) :=
        (continuous_const_smul (Real.sqrt n)⁻¹).measurable.comp (Finset.measurable_sum _ fun k _ => hV_meas k)
      rw [charFun_apply_real, charFun_apply]
      rw [integral_map (measurable_const.inner hSn_meas).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)),
        integral_map hSn_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      congr 1; ext ω
      simp only [Complex.ofReal_one, one_mul, real_inner_comm]
    have h_cf_rhs : charFun (μG.map id) 1 = charFun (multivariateGaussian (0 : Rd d) B) t := by
      rw [Measure.map_id, charFun_gaussianReal, charFun_multivariateGaussian hB_psd t]
      simp only [inner_zero_right, zero_mul, zero_sub, Complex.ofReal_zero]
      rw [Real.coe_toNNReal _ (variance_nonneg _ _), hZ0_var]
      simp
    simp only [ProbabilityMeasure.coe_mk] at h_cf1
    simp_rw [h_cf_lhs] at h_cf1
    rw [h_cf_rhs] at h_cf1
    simpa [ProbabilityMeasure.coe_mk, Measure.map_id] using h_cf1
  -- Apply Slutsky's theorem to (S n, MinvHat n)
  let W' : ℕ → Ω → Rd d := fun n ω =>
    WithLp.toLp 2 (Matrix.mulVec (Matrix.of (MinvHat n ω)) (S n ω).ofLp)
  let gMap : Rd d × (Fin d → Fin d → ℝ) → Rd d := fun p =>
    WithLp.toLp 2 (Matrix.mulVec (Matrix.of p.2) p.1.ofLp)
  have hgMap_cont : Continuous gMap := by
    refine (PiLp.continuous_toLp _ _).comp ?_
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous (fun p : Rd d × (Fin d → Fin d → ℝ) => p.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    have h2 : Continuous (fun p : Rd d × (Fin d → Fin d → ℝ) => p.1.ofLp j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp _ _).comp continuous_fst)
    exact h1.mul h2
  have hW'_clt : TendstoInDistribution W' Filter.atTop
      (fun z : Rd d => WithLp.toLp 2 (Matrix.mulVec M⁻¹ z.ofLp)) (fun _ => P) (multivariateGaussian 0 B) := by
    have h_eq : (fun ω : Rd d => WithLp.toLp 2 (Matrix.mulVec (Matrix.of fun i j => M⁻¹ i j) ω.ofLp)) =
        (fun z : Rd d => WithLp.toLp 2 (Matrix.mulVec M⁻¹ z.ofLp)) := rfl
    rw [← h_eq]
    simpa [W', gMap] using
      hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hgMap_cont hMinvHat_inProb
        (fun n => (hMinvHat_meas n).aemeasurable)
  have hM_sym : Matrix.transpose M = M := by
    ext i j
    simp only [Matrix.transpose_apply, M, secondMoment, Matrix.of_apply]
    congr 1; ext ω; ring
  have hMinv_sym : Matrix.transpose M⁻¹ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hM_sym]
  have h_law_id : (multivariateGaussian (0 : Rd d) B).map (fun z : Rd d => WithLp.toLp 2 (Matrix.mulVec M⁻¹ z.ofLp)) =
      (multivariateGaussian (0 : Rd d) (M⁻¹ * B * M⁻¹)).map id := by
    rw [Measure.map_id]
    exact charFun_multivariateGaussian_map_linear hB_psd M⁻¹ hMinv_sym
  have hW'_clt' : TendstoInDistribution W' Filter.atTop id (fun _ => P)
      (multivariateGaussian 0 (M⁻¹ * B * M⁻¹)) :=
    ⟨hW'_clt.forall_aemeasurable, aemeasurable_id,
      by simpa only [h_law_id] using hW'_clt.tendsto⟩
  -- Show W n - W' n → 0 in probability
  let W : ℕ → Ω → Rd d := fun n ω => Real.sqrt n • (betaHatN s β X ξ U n ω - β)
  have hW_meas : ∀ n, Measurable (W n) := by
    intro n
    have hb_meas : Measurable (betaHatN s β X ξ U n) := by
      let rhsVec : Ω → (Fin d → ℝ) := fun ω i =>
        (n : ℝ)⁻¹ * ∑ k : Fin n, sampleD s β X ξ U n ω k /
          s (sampleX X n ω k) (sampleY β X ξ n ω k) * sampleX X n ω k i * sampleY β X ξ n ω k
      have hrhs_meas : Measurable rhsVec := by
        refine measurable_pi_lambda _ fun i => ?_
        refine (Finset.measurable_sum _ fun k _ => ?_).const_mul _
        have hxi := (measurable_pi_apply i).comp ((PiLp.continuous_ofLp _ _).measurable.comp (hmeas_X k.val))
        exact (((hmeas_D k.val).div (hmeas_s k.val)).mul hxi).mul (hmeas_Y k.val)
      have h_eq : betaHatN s β X ξ U n = fun ω => WithLp.toLp 2 (Matrix.mulVec (Matrix.of (MinvHat n ω)) (rhsVec ω)) := by
        ext ω i
        simp only [betaHatN, betaHat, MinvHat, Mhat, WithLp.ofLp_toLp]
        rfl
      rw [h_eq]
      refine (PiLp.continuous_toLp _ _).measurable.comp ?_
      refine measurable_pi_lambda _ fun i => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.measurable_sum _ fun j _ => ?_
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hMinvHat_meas n))).mul
        ((measurable_pi_apply j).comp hrhs_meas)
    exact (continuous_const_smul (Real.sqrt n)).measurable.comp (hb_meas.sub measurable_const)
  have hdet_ae : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (Matrix.of (Mhat n ω)).det ≠ 0 := by
    filter_upwards [hMhat_ae] with ω hω
    have hdet_lim : Filter.Tendsto (fun n => (Matrix.of (Mhat n ω)).det) Filter.atTop (𝓝 M.det) :=
      ((continuous_id : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A)).matrix_det.continuousAt).tendsto.comp hω
    exact hdet_lim.eventually_ne hM_det
  have hWW'_ae : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => W n ω - W' n ω) Filter.atTop (𝓝 0) := by
    filter_upwards [hdet_ae] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω, Filter.eventually_ge_atTop 1] with n hdet hn1
    have hunit : IsUnit (Matrix.of (Mhat n ω)).det := Ne.isUnit hdet
    have hrhs_eq : (fun i => (n : ℝ)⁻¹ * ∑ k : Fin n, sampleD s β X ξ U n ω k /
        s (sampleX X n ω k) (sampleY β X ξ n ω k) * sampleX X n ω k i * sampleY β X ξ n ω k) =
        Matrix.mulVec (Matrix.of (Mhat n ω)) β.ofLp + ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V k ω).ofLp := by
      ext i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Mhat, gramHat,
        WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        V, sampleX, sampleY, sampleD, ipwY]
      rw [Fin.sum_univ_eq_sum_range (fun k => ipwD s β (X k) (ξ k) (U k) ω /
        s (X k ω) (inner ℝ (X k ω) β + ξ k ω) * (X k ω).ofLp i * (inner ℝ (X k ω) β + ξ k ω))]
      have hinner_eq : ∀ k : ℕ, inner ℝ (X k ω) β = ∑ j : Fin d, (X k ω j) * β.ofLp j := by
        intro k
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [hinner_eq, mul_add, Finset.sum_add_distrib, mul_add]
      congr 1
      · have h_sum_j : ∀ j : Fin d,
            (∑ x : Fin n, ipwD s β (X ↑x) (ξ ↑x) (U ↑x) ω /
              s (X ↑x ω) (∑ x_1, (X ↑x ω).ofLp x_1 * β.ofLp x_1 + ξ ↑x ω) * (X ↑x ω).ofLp i * (X ↑x ω).ofLp j) =
            ∑ k ∈ Finset.range n, ipwD s β (X k) (ξ k) (U k) ω /
              s (X k ω) (∑ x_1, (X k ω).ofLp x_1 * β.ofLp x_1 + ξ k ω) * (X k ω).ofLp i * (X k ω).ofLp j :=
          fun j => Fin.sum_univ_eq_sum_range (fun k => ipwD s β (X k) (ξ k) (U k) ω /
            s (X k ω) (∑ x_1, (X k ω).ofLp x_1 * β.ofLp x_1 + ξ k ω) * (X k ω).ofLp i * (X k ω).ofLp j) n
        simp_rw [h_sum_j, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have hbeta_eq : betaHatN s β X ξ U n ω - β =
        WithLp.toLp 2 (Matrix.mulVec (Matrix.of (MinvHat n ω)) ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V k ω).ofLp) := by
      rw [betaHatN, betaHat, hrhs_eq]
      have hM_eq : gramHat s n (sampleX X n ω) (sampleY β X ξ n ω) (sampleD s β X ξ U n ω) =
          Matrix.of (Mhat n ω) := rfl
      rw [hM_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
        Matrix.one_mulVec]
      ext i
      simp only [PiLp.sub_apply, Pi.add_apply, add_sub_cancel_left]
      rfl
    have hsqrt_eq : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hW_eq : W n ω = W' n ω := by
      simp only [W, W', hbeta_eq]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
        S, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc Real.sqrt n * (MinvHat n ω i j * ((n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, (V x ω).ofLp j))
          = MinvHat n ω i j * ((Real.sqrt n * (n : ℝ)⁻¹) * ∑ x ∈ Finset.range n, (V x ω).ofLp j) := by ring
        _ = MinvHat n ω i j * ((Real.sqrt n)⁻¹ * ∑ x ∈ Finset.range n, (V x ω).ofLp j) := by rw [hsqrt_eq]
    rw [hW_eq, sub_self]
  have hWW'_inProb : TendstoInMeasure P (W - W') Filter.atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) hWW'_ae
    have hW'_meas : Measurable (W' n) := by
      have hSn_meas : Measurable (S n) :=
        (continuous_const_smul (Real.sqrt n)⁻¹).measurable.comp (Finset.measurable_sum _ fun k _ => hV_meas k)
      exact hgMap_cont.measurable.comp (hSn_meas.prodMk (hMinvHat_meas n))
    exact ((hW_meas n).sub hW'_meas).aestronglyMeasurable
  exact tendstoInDistribution_of_tendstoInMeasure_sub W id hW'_clt' hWW'_inProb
    (fun n => (hW_meas n).aemeasurable)
