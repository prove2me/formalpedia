-- Prove2me | solution 1 for QuantumClockObstruction.uniform_loss_fails
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:33:30.019963+00:00
-- url     : https://prove2.me/submissions/fd165d26-b5f9-49f2-91b6-a62e8e99257f

import Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter NullConeGravity
open scoped Topology InnerProductSpace



open MeasureTheory Set Filter NullConeGravity
open scoped Topology InnerProductSpace
noncomputable section
namespace QuantumClockObstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev angularMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsProbabilityMeasure angularMeasure where
  measure_univ := by simp [angularMeasure, Real.volume_Ioc]

private abbrev ν : Measure (ℝ × ℝ) :=
  angularMeasure.prod (volume.restrict (Ioc (1/2:ℝ) 1))

private def angularHeat (y : ℝ) : ℝ := if y = 0 then 1 else min 1 (y^2)

def heatParameter (y v : ℝ) : ℝ := max (angularHeat y) (min 1 (3-4*v))

private theorem angular_heat_bounds (y : ℝ) : 0 < angularHeat y ∧ angularHeat y ≤ 1 := by
  by_cases hy : y = 0
  · simp [angularHeat,hy]
  · simp only [angularHeat, if_neg hy]
    exact ⟨lt_min zero_lt_one (sq_pos_of_ne_zero hy),min_le_left ..⟩

private theorem parameter_bounds (y v : ℝ) : 0 < heatParameter y v ∧ heatParameter y v ≤ 1 :=
  ⟨(angular_heat_bounds y).1.trans_le (le_max_left ..),
    max_le (angular_heat_bounds y).2 (min_le_left ..)⟩

private theorem parameter_measurable : Measurable (fun p : ℝ × ℝ => heatParameter p.1 p.2) := by
  have h : Measurable angularHeat := Measurable.ite (measurableSet_singleton 0)
    measurable_const (measurable_const.min (measurable_id.pow_const 2))
  exact (h.comp measurable_fst).max (measurable_const.min
    (measurable_const.sub (measurable_const.mul measurable_snd)))

private theorem scalar_energy (c t : ℝ) (x : H) :
    cutoffFocusingEnergy c (algebraMap ℝ (H →L[ℂ] H) t) x =
      cutoffClockSymbol c t * ‖x‖^2 := by
  let W := cfc (cutoffClockSymbol c) (algebraMap ℝ (H →L[ℂ] H) t)
  let S := CFC.sqrt W
  have hp : 0 ≤ W := cfc_nonneg fun a _ => inv_nonneg.mpr ((Real.exp_pos _).le.trans (le_max_right a _))
  have hS : S.adjoint = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg W))
  have hi : S.adjoint*S = W := by rw [hS]; exact CFC.sqrt_mul_sqrt_self W hp
  have e : (inner ℂ x (W x)).re = cutoffFocusingEnergy c (algebraMap ℝ (H →L[ℂ] H) t) x := by
    calc
      _ = (inner ℂ x (S.adjoint (S x))).re :=
        congrArg (fun A : H →L[ℂ] H => (inner ℂ x (A x)).re) hi.symm
      _ = (inner ℂ (S x) (S x)).re := congrArg Complex.re (S.adjoint_inner_right x (S x))
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)
  rw [← e]
  dsimp only [W]
  rw [cfc_algebraMap]
  change RCLike.re (inner ℂ x ((algebraMap ℝ (H →L[ℂ] H) _) x)) = _
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ (cutoffClockSymbol c t) (1:H →L[ℂ] H),
    smul_apply, one_apply_eq_self, inner_smul_right, RCLike.algebraMap_eq_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

private def weight (c : ℝ) (p : ℝ × ℝ) : ℝ := cutoffClockSymbol c (heatParameter p.1 p.2)

private theorem weight_measurable (c : ℝ) : Measurable (weight c) :=
  (parameter_measurable.max measurable_const).inv

private theorem weight_nonneg (c : ℝ) (p : ℝ × ℝ) : 0 ≤ weight c p :=
  inv_nonneg.mpr ((Real.exp_pos _).le.trans (le_max_right ..))

private theorem weight_integrable (c : ℝ) : Integrable (weight c) ν := by
  apply (integrable_const (Real.exp c)).mono' (weight_measurable c).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg c p)]
  calc
    _ ≤ (Real.exp (-c))⁻¹ := (inv_le_inv₀ ((Real.exp_pos _).trans_le (le_max_right ..))
      (Real.exp_pos _)).mpr (le_max_right ..)
    _ = _ := by rw [Real.exp_neg, inv_inv]

private abbrev identityRoot : H →ₗ.[ℂ] H := (1 : H →L[ℂ] H).toPMap ⊤

omit [CompleteSpace H] in
private theorem identity_action (x : H) : angularRootAction identityRoot x = x := by
  classical
  have hx : x ∈ (identityRoot (H := H)).domain := Submodule.mem_top
  rw [angularRootAction, dif_pos hx]
  rfl

omit [CompleteSpace H] in
private theorem identity_density (x : H) : angularDensityAction identityRoot x = x := by
  simp only [angularDensityAction, identity_action]

/-- Unit area and unit total density. The heat acts by positive scalar multiplication. -/
def exampleSector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    FixedAreaClockSector angularMeasure (1/2) H where
  area := 1
  area_pos := zero_lt_one
  angularRoot := fun _ => identityRoot
  root_selfAdjoint := by
    intro y
    change (identityRoot (H := H)).adjoint = identityRoot
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense
      (1:H →L[ℂ] H) (by simp : Dense ((⊤ : Submodule ℂ H) : Set H))]
    exact congrArg (fun T : H →L[ℂ] H => T.toPMap (⊤ : Submodule ℂ H))
      (ContinuousLinearMap.adjoint_one (𝕜 := ℂ) (E := H))
  root_nonneg := by
    intro y x
    change 0 ≤ RCLike.re (inner ℂ (x:H) (x:H))
    rw [inner_self_eq_norm_sq]
    exact sq_nonneg _
  squareDomain := fun x => Eventually.of_forall fun _ => ⟨Submodule.mem_top,Submodule.mem_top⟩
  totalDensity := 1
  totalDensity_nonneg := zero_le_one
  firstMoment := by
    intro x
    simp only [identity_action, CFC.sqrt_one, one_apply_eq_self]
    exact ⟨integrable_const _,by simp⟩
  fixedArea := by
    intro x
    simp only [identity_density, one_mul]
    exact ⟨integrable_const _,by simp⟩
  heat := fun y v => algebraMap ℝ (H →L[ℂ] H) (heatParameter y v)
  heat_bounds := by
    intro y v _
    exact ⟨algebraMap_nonneg _ (parameter_bounds y v).1.le, by
      simpa only [map_one] using algebraMap_mono (H →L[ℂ] H) (parameter_bounds y v).2⟩
  measurable_energy := by
    intro c _ x
    simp only [identity_density, scalar_energy]
    exact ((weight_measurable c).mul measurable_const).aestronglyMeasurable

/-- Every individual heat is exp(-ξ)I for a finite ξ ≥ 0. -/
theorem pointwise_positive_heat (y v : ℝ) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ 0 < Real.exp (-ξ) ∧
      (exampleSector H).heat y v = algebraMap ℝ (H →L[ℂ] H) (Real.exp (-ξ)) := by
  obtain ⟨hp, hle⟩ := parameter_bounds y v
  exact ⟨-Real.log (heatParameter y v), neg_nonneg.mpr (Real.log_nonpos hp.le hle),
    Real.exp_pos _, by simp [exampleSector, Real.exp_log hp]⟩

def q (k : ℕ) : ℝ := ∫ p, weight k p ∂ν

private theorem q_nonneg (k : ℕ) : 0 ≤ q k := integral_nonneg (weight_nonneg _)

private def asDomain (x : H) : (exampleSector H).formDomain :=
  (CFC.sqrt (exampleSector H).totalDensity).toLinearMap.rangeRestrict x

private theorem asDomain_val (x : H) : (asDomain x : H) = x := by
  change (CFC.sqrt (1 : H →L[ℂ] H)) x = x
  rw [CFC.sqrt_one,one_apply_eq_self]

private theorem inverse_val (x : (exampleSector H).formDomain) :
    (exampleSector H).inverseDensityRoot x = (x:H) := by
  have h := ((cutoff_clock_form_bounds (exampleSector H) (by constructor <;> norm_num) 0 le_rfl).2.2.2.2 x).1
  change (CFC.sqrt (1 : H →L[ℂ] H)) _ = _ at h
  simpa only [CFC.sqrt_one, one_apply_eq_self] using h

private theorem scalar_form (k : ℕ) (x : (exampleSector H).formDomain) :
    cutoffClockForm (exampleSector H) k x = q k * ‖(x:H)‖^2 := by
  unfold cutoffClockForm
  rw [inverse_val]
  change (∫ p : ℝ × ℝ, cutoffFocusingEnergy k (algebraMap ℝ (H →L[ℂ] H) (heatParameter p.1 p.2))
    (angularDensityAction identityRoot (x:H)) ∂ν) = _
  simp_rw [identity_density, scalar_energy]
  exact integral_mul_const ..

/-- On an angular interval of length exp(-k/2) and an affine interval of length 1/4
the cutoff is saturated. The product gives at least exp(k/2)/4 in the scalar form. -/
private theorem q_lower (k : ℕ) : Real.exp ((k:ℝ)/2)/4 ≤ q k := by
  let b := Real.exp (-(k:ℝ)/2)
  have hb : 0 < b := Real.exp_pos _
  have h1 : b ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
  let s := Ioc 0 b ×ˢ Ioc (3/4:ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Ioc
  have hvol : ν.real s = b*(1/4:ℝ) := by
    change (angularMeasure.prod (volume.restrict (Ioc (1/2:ℝ) 1))).real
      (Ioc 0 b ×ˢ Ioc (3/4:ℝ) 1) = _
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change angularMeasure.real (Ioc 0 b) * (volume.restrict (Ioc (1/2:ℝ) 1)).real (Ioc (3/4:ℝ) 1) = _
    rw [measureReal_restrict_apply measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc le_rfl h1),
      inter_eq_left.mpr (Ioc_subset_Ioc (by norm_num : (1/2:ℝ) ≤ 3/4) le_rfl),
      Real.volume_real_Ioc_of_le hb.le, Real.volume_real_Ioc_of_le (by norm_num : (3/4:ℝ) ≤ 1)]
    ring
  have hsaturate (p : ℝ × ℝ) (h : p ∈ s) : weight k p = Real.exp k := by
    obtain ⟨⟨hy,hyb⟩,hv,_⟩ := h
    have hsquare : p.1^2 ≤ Real.exp (-(k:ℝ)) := by
      have sq := (sq_le_sq₀ hy.le hb.le).2 hyb
      have beq : b^2 = Real.exp (-(k:ℝ)) := by
        dsimp only [b]
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      rwa [beq] at sq
    have hang : angularHeat p.1 ≤ Real.exp (-(k:ℝ)) := by
      simpa only [angularHeat,if_neg hy.ne'] using (min_le_right (1:ℝ) (p.1^2)).trans hsquare
    have hv' : min (1:ℝ) (3-4*p.2) ≤ Real.exp (-(k:ℝ)) :=
      (min_le_right ..).trans (by linarith [Real.exp_pos (-(k:ℝ))])
    unfold weight cutoffClockSymbol heatParameter
    rw [max_eq_right (max_le hang hv'),Real.exp_neg,inv_inv]
  have hi : (∫ p, s.indicator (fun _ => Real.exp (k:ℝ)) p ∂ν) ≤ q k := by
    apply integral_mono ((integrable_const _).indicator hs) (weight_integrable _)
    intro p
    by_cases hp : p ∈ s
    · rw [indicator_of_mem hp, hsaturate p hp]
    · rw [indicator_of_notMem hp]
      exact weight_nonneg _ _
  rw [integral_indicator_const _ hs,hvol,smul_eq_mul] at hi
  have hmul : b * Real.exp (k:ℝ) = Real.exp ((k:ℝ)/2) := by
    dsimp only [b]
    rw [← Real.exp_add]
    congr 1
    ring
  linarith only [hi,hmul]

private theorem q_unbounded : Tendsto q atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨N,hN⟩ := exists_nat_ge (8*B)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hkn : (N:ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr hk
  linarith [Real.add_one_le_exp ((k:ℝ)/2), q_lower k]

private def a (j k : ℕ) : ℝ := ((j:ℝ)+1)/(((j:ℝ)+1)+q k)

def resolvent (ω : H) (j k : ℕ) : (exampleSector H).formDomain :=
  asDomain (((a j k : ℝ) : ℂ) • ω)

private theorem a_nonneg (j k : ℕ) : 0 ≤ a j k := by
  apply div_nonneg (by positivity) (add_nonneg (by positivity) (q_nonneg k))

private theorem resolvent_val (ω : H) (j k : ℕ) :
    (resolvent ω j k : H) = ((a j k : ℝ) : ℂ) • ω := asDomain_val _

private theorem overlap (ω : H) (hn : ‖ω‖ = 1) (j k : ℕ) :
    (inner ℂ ω (resolvent ω j k:H)).re = a j k := by
  have self : (inner ℂ ω ω).re = ‖ω‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) ω
  rw [resolvent_val,inner_smul_right,Complex.re_ofReal_mul,self,hn]
  ring

/-- These are the actual finite-cutoff minimizers: they satisfy (C.12) for every trial vector. -/
theorem exact_cutoff_resolvent (ω : H) (hn : ‖ω‖=1) (j k : ℕ) (y : (exampleSector H).formDomain) :
    ‖(y:H)-ω‖^2 + cutoffClockForm (exampleSector H) k y/((j:ℝ)+1) =
      (1-(inner ℂ ω (resolvent ω j k:H)).re) + ‖(y:H)-(resolvent ω j k:H)‖^2 +
        cutoffClockForm (exampleSector H) k (y-resolvent ω j k)/((j:ℝ)+1) := by
  have hL : 0 < (j:ℝ)+1 := by positivity
  have hd := add_pos_of_pos_of_nonneg hL (q_nonneg k)
  have mixed : RCLike.re (inner ℂ (y:H) (((a j k : ℝ) : ℂ) • ω)) =
      a j k * RCLike.re (inner ℂ (y:H) ω) := by
    change (inner ℂ (y:H) (((a j k : ℝ) : ℂ) • ω)).re = a j k * (inner ℂ (y:H) ω).re
    rw [inner_smul_right, Complex.re_ofReal_mul]
  rw [overlap ω hn]
  simp only [scalar_form, Submodule.coe_sub, resolvent_val]
  simp only [norm_sub_sq (𝕜 := ℂ), mixed, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a_nonneg j k),hn,one_pow,mul_one]
  dsimp only [a]
  field_simp [hL.ne',hd.ne']
  <;> ring

/-- The supremum of the exact loss is one at each fixed scale, even for a unit coherent vector. -/
theorem loss_sup_eq_one (ω : H) (hn : ‖ω‖=1) (j : ℕ) :
    (⨆ k : ℕ, 1-(inner ℂ ω (resolvent ω j k:H)).re) = 1 := by
  simp_rw [overlap ω hn]
  have hlim : Tendsto (fun k => 1-a j k) atTop (𝓝 1) := by
    have hd := tendsto_atTop_add_const_left atTop ((j:ℝ)+1) q_unbounded
    simpa [a] using (tendsto_const_nhds (x := (1:ℝ))).sub (hd.const_div_atTop ((j:ℝ)+1))
  have hub (k : ℕ) : 1-a j k ≤ 1 := sub_le_self _ (a_nonneg j k)
  apply le_antisymm (ciSup_le hub)
  exact le_of_tendsto' hlim fun k => le_ciSup (f := fun n => 1-a j n)
    ⟨1, by rintro _ ⟨n,rfl⟩; exact hub n⟩ k

theorem checked_uniform_loss_fails (ω : H) (hn : ‖ω‖=1) :
    ¬ Tendsto (fun j : ℕ => ⨆ k : ℕ, 1-(inner ℂ ω (resolvent ω j k:H)).re) atTop (𝓝 0) := by
  simp_rw [loss_sup_eq_one ω hn]
  intro h
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) h)

end QuantumClockObstruction
end


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : H) (hn : ‖ω‖ = 1) :
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc (1 / 2 : ℝ) 1))
    let heat : ℝ → ℝ → ℝ := fun y v =>
      max (if y = 0 then 1 else min 1 (y ^ 2)) (min 1 (3 - 4 * v))
    let q : ℕ → ℝ := fun k =>
      ∫ p : ℝ × ℝ, (max (heat p.1 p.2) (Real.exp (-(k : ℝ))))⁻¹ ∂μ
    ¬ Tendsto (fun j : ℕ => ⨆ k : ℕ,
      1 - (inner ℂ ω (((((j : ℝ) + 1) / ((j : ℝ) + 1 + q k) : ℝ) : ℂ) • ω)).re)
      atTop (𝓝 0) := by
  simpa only [QuantumClockObstruction.resolvent_val, QuantumClockObstruction.a,
    QuantumClockObstruction.q, QuantumClockObstruction.weight, NullConeGravity.cutoffClockSymbol,
    QuantumClockObstruction.heatParameter, QuantumClockObstruction.angularHeat,
    QuantumClockObstruction.ν, QuantumClockObstruction.angularMeasure] using
    QuantumClockObstruction.checked_uniform_loss_fails ω hn
