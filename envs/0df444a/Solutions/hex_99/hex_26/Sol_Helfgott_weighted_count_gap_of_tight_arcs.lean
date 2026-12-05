-- Prove2me | solution 1 for Helfgott.weighted_count_gap_of_tight_arcs
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T05:13:45.100192+00:00
-- url     : https://prove2.me/submissions/92be81e8-b6a0-474e-bd3f-0646beff5b98

import Theorems.hex_f3.hex_9b.Thm_Helfgott_etaPlus_etaStar_counting
import Theorems.hex_f8.hex_19.Thm_Helfgott_etaPlus_vonMangoldt_summable
import Theorems.hex_33.hex_65.Thm_Helfgott_etaStar_vonMangoldt_summable
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators

namespace Helfgott

lemma norm_term (d : ℂ) (k : ℤ) (α : AddCircle (1 : ℝ)) :
    ‖d * fourier k α‖ = ‖d‖ := by
  simp [fourier_apply, Circle.norm_coe]

lemma expSum_continuous (a : ℕ → ℂ) (ha : Summable a) : Continuous (expSum a) := by
  unfold expSum
  apply continuous_tsum (f := fun (n : ℕ) (α : AddCircle (1 : ℝ)) => a n*fourier (n : ℤ) α)
    (fun (n : ℕ) => continuous_const.mul (map_continuous (fourier (n : ℤ)))) ha.norm
  intro n α
  rw [norm_term]

lemma coordinatedExpSum_continuous (η : ℝ → ℝ) (x : ℝ)
    (hη : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n*η ((n : ℝ)/x))) :
    Continuous (coordinatedExpSum η x) :=
  expSum_continuous _ (Complex.summable_ofReal.mpr hη)

lemma majorArcs_isOpen (δ : ℝ) (r : ℕ) (x : ℝ) : IsOpen (majorArcs δ r x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro α hα
  rcases hα with ⟨q,a,hq,ha,hcop,hodd | heven⟩
  · have ho : IsOpen {β : AddCircle (1 : ℝ) |
        dist β ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) < δ*r/(2*q*x)} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    apply Filter.mem_of_superset (ho.mem_nhds hodd.2.2)
    intro β hβ
    exact ⟨q,a,hq,ha,hcop,Or.inl ⟨hodd.1,hodd.2.1,hβ⟩⟩
  · have he : IsOpen {β : AddCircle (1 : ℝ) |
        dist β ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) < δ*r/(q*x)} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    apply Filter.mem_of_superset (he.mem_nhds heven.2.2)
    intro β hβ
    exact ⟨q,a,hq,ha,hcop,Or.inr ⟨heven.1,heven.2.1,hβ⟩⟩

lemma ternaryIntegrand_continuous (x : ℝ) (hx : 0 < x) (N : ℕ) :
    Continuous (ternaryIntegrand x N) := by
  have hp := coordinatedExpSum_continuous etaPlus x (etaPlus_vonMangoldt_summable x hx)
  have hs := coordinatedExpSum_continuous etaStar x (etaStar_vonMangoldt_summable x hx)
  exact ((hp.mul hp).mul hs).mul (map_continuous (fourier (-(N : ℤ))))

lemma ternaryIntegrand_integrable (x : ℝ) (hx : 0 < x) (N : ℕ) :
    Integrable (ternaryIntegrand x N) AddCircle.haarAddCircle := by
  apply (ternaryIntegrand_continuous x hx N).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro isCompact_univ (by simp)

lemma ternaryIntegrand_norm (x : ℝ) (N : ℕ) (α : AddCircle (1 : ℝ)) :
    ‖ternaryIntegrand x N α‖ =
      ‖coordinatedExpSum etaPlus x α‖^2 * ‖coordinatedExpSum etaStar x α‖ := by
  unfold ternaryIntegrand
  simp only [norm_mul]
  have hf : ‖fourier (-(N : ℤ)) α‖ = 1 := by simp [fourier_apply,Circle.norm_coe]
  rw [hf,mul_one,pow_two]

lemma minorArc_real_part_lower (x : ℝ) (N : ℕ) :
    -minorArcMass x ≤
      (∫ α in (majorArcs 8 150000 x)ᶜ, ternaryIntegrand x N α
        ∂AddCircle.haarAddCircle).re := by
  have hn : ‖∫ α in (majorArcs 8 150000 x)ᶜ, ternaryIntegrand x N α
        ∂AddCircle.haarAddCircle‖ ≤ minorArcMass x := by
    apply (norm_integral_le_integral_norm _).trans_eq
    unfold minorArcMass
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (ternaryIntegrand_norm x N)
  have hr := (abs_le.mp (Complex.abs_re_le_norm
    (∫ α in (majorArcs 8 150000 x)ᶜ, ternaryIntegrand x N α
      ∂AddCircle.haarAddCircle))).1
  linarith

lemma goldbach_denominator_bounds :
    (2 : ℝ) ≤ 2+9/(196*Real.sqrt (2*Real.pi)) ∧
    2+9/(196*Real.sqrt (2*Real.pi)) ≤ (203/100 : ℝ) := by
  have hs0 : 0 ≤ Real.sqrt (2*Real.pi) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hs : (2 : ℝ) ≤ Real.sqrt (2*Real.pi) := by nlinarith [Real.pi_gt_three]
  have hsp : 0 < 196*Real.sqrt (2*Real.pi) := by positivity
  constructor
  · have h : 0 ≤ 9/(196*Real.sqrt (2*Real.pi)) := by positivity
    linarith
  · have h : 9/(196*Real.sqrt (2*Real.pi)) ≤ (3/100 : ℝ) := by
      apply (div_le_iff₀ hsp).mpr
      nlinarith
    linarith

lemma goldbachScale_pos (N : ℕ) (hN : 0 < N) : 0 < goldbachScale N := by
  have hd := goldbach_denominator_bounds.1
  unfold goldbachScale
  apply div_pos (by exact_mod_cast hN)
  linarith

lemma goldbachScale_le_relation (N : ℕ) :
    (N : ℝ) ≤ (203/100 : ℝ)*goldbachScale N := by
  have hd := goldbach_denominator_bounds
  have hp : 0 < 2+9/(196*Real.sqrt (2*Real.pi)) := by linarith [hd.1]
  have hx : 0 ≤ goldbachScale N := by unfold goldbachScale; positivity
  have he : goldbachScale N*(2+9/(196*Real.sqrt (2*Real.pi))) = (N : ℝ) := by
    unfold goldbachScale
    exact div_mul_cancel₀ _ hp.ne'
  have h := mul_le_mul_of_nonneg_left hd.2 hx
  rw [he] at h
  simpa only [mul_comm] using h

end Helfgott

open Helfgott

theorem solution (N : ℕ) (hN : 0 < N)
    (hmajor : (1058259/1000000 : ℝ)*((goldbachScale N)^2/49) ≤
      (∫ α in majorArcs 8 150000 (goldbachScale N),
        ternaryIntegrand (goldbachScale N) N α ∂AddCircle.haarAddCircle).re)
    (hminor : minorArcMass (goldbachScale N) ≤
      (100948/100000 : ℝ)*((goldbachScale N)^2/49)) :
    (1/5000 : ℝ)*(N : ℝ)^2 <
      ∑ t ∈ tripleIndices N,
        weightedTripleTerm (fun n => etaPlus ((n : ℝ)/(goldbachScale N)))
          (fun n => etaStar ((n : ℝ)/(goldbachScale N))) t := by
  let x := goldbachScale N
  have hx0 : 0 < x := goldbachScale_pos N hN
  have heq := integral_add_compl (majorArcs_isOpen 8 150000 x).measurableSet
    (ternaryIntegrand_integrable x hx0 N)
  have hcount : (∫ α : AddCircle (1:ℝ),ternaryIntegrand x N α ∂AddCircle.haarAddCircle) =
    ((∑ t ∈ tripleIndices N,weightedTripleTerm (fun n => etaPlus ((n:ℝ)/x))
      (fun n => etaStar ((n:ℝ)/x)) t:ℝ):ℂ) := etaPlus_etaStar_counting x hx0 N
  rw [hcount] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re,Complex.ofReal_re] at hre
  have hl := minorArc_real_part_lower x N
  have hs := goldbachScale_le_relation N
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) hs 2
  rw [mul_pow] at hsq
  have hx2 : 0 < x^2 := sq_pos_of_pos hx0
  change (1/5000:ℝ)*(N:ℝ)^2 <
    ∑ t ∈ tripleIndices N,weightedTripleTerm (fun n => etaPlus ((n:ℝ)/x))
      (fun n => etaStar ((n:ℝ)/x)) t
  change (1058259/1000000:ℝ)*(x^2/49) ≤ _ at hmajor
  change minorArcMass x ≤ (100948/100000:ℝ)*(x^2/49) at hminor
  change (N:ℝ)^2 ≤ (203/100:ℝ)^2*x^2 at hsq
  nlinarith
