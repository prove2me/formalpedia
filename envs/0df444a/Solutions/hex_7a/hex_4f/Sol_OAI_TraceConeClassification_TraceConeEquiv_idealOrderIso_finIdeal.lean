-- Prove2me | solution 1 for OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_finIdeal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T15:07:10.653219+00:00
-- url     : https://prove2.me/submissions/745e46ea-3c3f-4c88-ae9a-722bb052530d

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a8.hex_42.Def_TraceIdealTransportIdealOrderIso
import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal
import Theorems.hex_dc.hex_4f.Thm_OAI_TraceConeClassification_closed_ideal_weight_exists
import Theorems.hex_cb.hex_f3.Thm_OAI_TraceConeClassification_ClosedIdeal_finiteIdeal_weight
import Theorems.hex_d4.hex_83.Thm_OAI_TraceConeClassification_closedIdealEquivOfAdditive_weight
import Theorems.hex_cb.hex_ba.Thm_OAI_TraceConeClassification_ExtendedTrace_isClosed_finiteIdeal
import Theorems.hex_d8.hex_97.Thm_OAI_TraceConeClassification_ExtendedTrace_mul_mem_finiteIdeal_left
import Theorems.hex_44.hex_4e.Thm_OAI_TraceConeClassification_ExtendedTrace_mul_mem_finiteIdeal_right
set_option autoImplicit false

namespace OAI

theorem _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (hab : a ≤ b) (ha : 0 ≤ a) : ‖a‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le ha hab

/-- Mathlib d13f23b's `Unitization.inr_le_inr_iff`: the order of a C⋆-algebra is the one of its unitization
(TraceCone FiniteIdeal, q526). -/
theorem _root_.Unitization.inr_le_inr_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} : (a : Unitization ℂ A) ≤ b ↔ a ≤ b := by
  rw [← sub_nonneg, ← Unitization.inr_sub, Unitization.inr_nonneg_iff, sub_nonneg]

end OAI

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
section
variable (τ : ExtendedTrace A)

lemma monotone : Monotone τ := by
  intro a b hab
  let c : Positive A := ⟨b.1 - a.1, sub_nonneg.mpr hab⟩
  have hac : Positive.add a c = b := Subtype.ext (add_sub_cancel _ _)
  calc
    τ a ≤ τ a + τ c := le_add_right le_rfl
    _ = τ b := by rw [← τ.map_add, hac]

lemma map_scale_all (r : ℝ≥0) (a : Positive A) :
    τ (Positive.scale r a) = (r : ℝ≥0∞) * τ a := by
  rcases eq_or_lt_of_le r.2 with h | h
  · have hr : r = 0 := NNReal.eq (by simpa using h.symm)
    subst r
    simpa [Positive.scale, Positive.zero] using τ.map_zero
  · exact τ.map_scale r h a

end
end ExtendedTrace

namespace Positive
section

lemma cut_le (a : Positive A) (ε : ℝ≥0) : cut a ε ≤ a := by
  change cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1 ≤ a.1
  conv_rhs => rw [← cfcₙ_id ℝ a.1 a.2.isSelfAdjoint]
  refine cfcₙ_mono ?_ (by fun_prop) (by fun_prop) ?_ rfl
  · intro t ht
    exact max_le (sub_le_self _ ε.2) (quasispectrum_nonneg_of_nonneg a.1 a.2 t ht)
  · simp

lemma norm_cut_sub_le (a : Positive A) (ε : ℝ≥0) :
    ‖(cut a ε).1 - a.1‖ ≤ ε := by
  rw [norm_sub_rev]
  have heq : a.1 - (cut a ε).1 =
      cfcₙ (fun t : ℝ => t - max (t - (ε : ℝ)) 0) a.1 := by
    rw [cfcₙ_sub (fun t : ℝ => t) (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1
      (by fun_prop) rfl (by fun_prop) (by simp)]
    simp only [cfcₙ_id' ℝ a.1 a.2.isSelfAdjoint, cut]
  rw [heq]
  apply norm_cfcₙ_le
  intro t ht
  have ht0 := quasispectrum_nonneg_of_nonneg a.1 a.2 t ht
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hm : max (t - (ε : ℝ)) 0 ≤ t := max_le (sub_le_self _ ε.2) ht0
    exact (neg_nonpos.mpr ε.2).trans (sub_nonneg.mpr hm)
  · have hm := le_max_left (t - (ε : ℝ)) 0
    linarith

lemma tendsto_cut_reciprocal (a : Positive A) :
    Tendsto (fun n : ℕ => cut a (1 / (n + 1))) atTop (𝓝 a) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cut_sub_le _ _)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end
end Positive

section
variable (A)

theorem trace_eq_iSup_positive_cuts (τ : ExtendedTrace A) (a : Positive A) :
    τ a = ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε) := by
  apply le_antisymm
  · let c := ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε)
    apply (τ.lowerSemicontinuous.isClosed_preimage c).mem_of_tendsto
        (Positive.tendsto_cut_reciprocal a)
    apply Filter.Eventually.of_forall
    intro n
    change τ (Positive.cut a (1 / (n + 1))) ≤ c
    exact le_iSup_of_le (1 / (n + 1)) (le_iSup_of_le (by positivity) le_rfl)
  · exact iSup_le fun ε => iSup_le fun _ => τ.monotone (Positive.cut_le a ε)

end
section

def positiveCut (b : A) (δ : ℝ) : A := cfcₙ (fun t : ℝ => max (t - δ) 0) b

def cutTransfer (δ t : ℝ) : ℝ := Real.sqrt (max (t - δ) 0 / max t δ)

lemma cutTransfer_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (cutTransfer δ) := by
  unfold cutTransfer
  apply Continuous.sqrt
  exact (continuous_id.sub continuous_const |>.max continuous_const).div
    (continuous_id.max continuous_const) (fun t => ne_of_gt (hδ.trans_le (le_max_right t δ)))

lemma cutTransfer_zero {δ : ℝ} (hδ : 0 < δ) : cutTransfer δ 0 = 0 := by
  simp [cutTransfer, max_eq_right hδ.le, max_eq_right (neg_nonpos.mpr hδ.le)]

lemma cutTransfer_sq {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * cutTransfer δ t = max (t - δ) 0 / max t δ := by
  exact Real.mul_self_sqrt (div_nonneg (le_max_right _ _) (hδ.le.trans (le_max_right t δ)))

lemma cutTransfer_product {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * t * cutTransfer δ t = max (t - δ) 0 := by
  rw [mul_right_comm, cutTransfer_sq hδ]
  by_cases h : δ ≤ t
  · rw [max_eq_left h]
    exact div_mul_cancel₀ _ (ne_of_gt (hδ.trans_le h))
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    simp

lemma cutTransfer_bound {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * cutTransfer δ t ≤ δ⁻¹ * max (t - δ) 0 := by
  rw [cutTransfer_sq hδ, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (le_max_right _ _) hδ (le_max_right _ _)

lemma cutTransfer_cfc_product {b : A} (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    let g := cfcₙ (cutTransfer δ) b
    g * b * g = positiveCut b δ := by
  have hc := (cutTransfer_continuous hδ).continuousOn (s := quasispectrum ℝ b)
  have hz := cutTransfer_zero hδ
  have hid : ContinuousOn (fun t : ℝ => t) (quasispectrum ℝ b) := continuous_id.continuousOn
  dsimp only
  calc
    cfcₙ (cutTransfer δ) b * b * cfcₙ (cutTransfer δ) b =
        cfcₙ (cutTransfer δ) b * cfcₙ (fun t : ℝ => t) b * cfcₙ (cutTransfer δ) b := by
      rw [cfcₙ_id' ℝ b]
    _ = cfcₙ (fun t : ℝ => cutTransfer δ t * t * cutTransfer δ t) b := by
      rw [cfcₙ_mul (fun t : ℝ => cutTransfer δ t * t) (cutTransfer δ) b
        (hf := hc.mul hid) (hf0 := by simp [hz]) (hg := hc) (hg0 := hz)]
      rw [cfcₙ_mul (cutTransfer δ) (fun t : ℝ => t) b
        (hf := hc) (hf0 := hz) (hg := hid) (hg0 := rfl)]
    _ = positiveCut b δ := cfcₙ_congr (fun t _ => cutTransfer_product hδ)

lemma cutTransfer_cfc_bound {b : A} {δ : ℝ} (hδ : 0 < δ) :
    let g := cfcₙ (cutTransfer δ) b
    g * g ≤ δ⁻¹ • positiveCut b δ := by
  have hc := (cutTransfer_continuous hδ).continuousOn (s := quasispectrum ℝ b)
  have hz := cutTransfer_zero hδ
  have hcut : ContinuousOn (fun t : ℝ => max (t - δ) 0) (quasispectrum ℝ b) :=
    (continuous_id.sub continuous_const |>.max continuous_const).continuousOn
  have hzcut : max (0 - δ) 0 = 0 := max_eq_right (by linarith)
  dsimp only
  calc
    cfcₙ (cutTransfer δ) b * cfcₙ (cutTransfer δ) b =
        cfcₙ (fun t : ℝ => cutTransfer δ t * cutTransfer δ t) b := by
      rw [cfcₙ_mul (cutTransfer δ) (cutTransfer δ) b
        (hf := hc) (hf0 := hz) (hg := hc) (hg0 := hz)]
    _ ≤ cfcₙ (fun t : ℝ => δ⁻¹ * max (t - δ) 0) b :=
      cfcₙ_mono (fun t _ => cutTransfer_bound hδ)
        (hf := hc.mul hc) (hf0 := by simp [hz])
        (hg := continuousOn_const.mul hcut) (hg0 := by change δ⁻¹ * max (0 - δ) 0 = 0; rw [hzcut, mul_zero])
    _ = δ⁻¹ • positiveCut b δ :=
      cfcₙ_const_mul δ⁻¹ (fun t : ℝ => max (t - δ) 0) b (hf := hcut) (h0 := hzcut)

end
namespace Positive
section

def conjugate (x : A) (b : Positive A) : Positive A :=
  ⟨star x * b.1 * x, star_left_conjugate_nonneg b.2 x⟩

end
end Positive

namespace ExtendedTrace
section

lemma conjugate_le (τ : ExtendedTrace A) (x : A) (b : Positive A) :
    τ (Positive.conjugate x b) ≤ (‖x * star x‖₊ : ℝ≥0∞) * τ b := by
  let y := CFC.sqrt b.1 * x
  have hs : star (CFC.sqrt b.1) = CFC.sqrt b.1 :=
    (CFC.sqrt_nonneg b.1).isSelfAdjoint.star_eq
  have hy : Positive.starMul y = Positive.conjugate x b := by
    apply Subtype.ext
    dsimp [Positive.starMul, Positive.conjugate, y]
    calc
      star (CFC.sqrt b.1 * x) * (CFC.sqrt b.1 * x) =
          star x * (CFC.sqrt b.1 * CFC.sqrt b.1) * x := by simp only [star_mul, hs, mul_assoc]
      _ = star x * b.1 * x := by rw [CFC.sqrt_mul_sqrt_self _ b.2]
  have hbound : Positive.mulStar y ≤ Positive.scale ‖x * star x‖₊ b := by
    have h := CStarAlgebra.star_left_conjugate_le_norm_smul
      (a := CFC.sqrt b.1) (b := x * star x)
    change y * star y ≤ ‖x * star x‖ • b.1
    simpa only [y, star_mul, hs, mul_assoc, CFC.sqrt_mul_sqrt_self _ b.2] using h
  calc
    τ (Positive.conjugate x b) = τ (Positive.starMul y) := congrArg τ hy.symm
    _ = τ (Positive.mulStar y) := τ.tracial y
    _ ≤ τ (Positive.scale ‖x * star x‖₊ b) := τ.monotone hbound
    _ = _ := τ.map_scale_all _ _

lemma conjugate_finite (τ : ExtendedTrace A) (x : A) (b : Positive A) (hb : τ b < ∞) :
    τ (Positive.conjugate x b) < ∞ :=
  (τ.conjugate_le x b).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)

end
end ExtendedTrace

section

theorem trace_cut_finite_of_near_finite (τ : ExtendedTrace A) (a b : Positive A)
    (ε : ℝ≥0) (hε : 0 < ε) (hab : ‖a.1 - b.1‖ < ε) (hb : τ b < ∞) :
    τ (Positive.cut a ε) < ∞ := by
  let g := cfcₙ (cutTransfer (ε : ℝ)) a.1
  have hε' : (0 : ℝ) < ε := hε
  have hg : g * a.1 * g = (Positive.cut a ε).1 := cutTransfer_cfc_product a.2 hε'
  have hgpos : 0 ≤ g := cfcₙ_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hgstar : star g = g := hgpos.isSelfAdjoint.star_eq
  have hgbound : g * g ≤ (ε : ℝ)⁻¹ • (Positive.cut a ε).1 := cutTransfer_cfc_bound hε'
  have hraw : (Positive.cut a ε).1 - g * b.1 * g ≤ ‖a.1 - b.1‖ • (g * g) := by
    have h := CStarAlgebra.star_left_conjugate_le_norm_smul
      (a := g) (b := a.1 - b.1) (a.2.isSelfAdjoint.sub b.2.isSelfAdjoint)
    simpa only [hgstar, mul_sub, sub_mul, hg] using h
  have hscaled : ‖a.1 - b.1‖ • (g * g) ≤
      (‖a.1 - b.1‖ / (ε : ℝ)) • (Positive.cut a ε).1 := by
    simpa only [smul_smul, div_eq_mul_inv] using
      smul_le_smul_of_nonneg_left hgbound (norm_nonneg (a.1 - b.1))
  have horder : (1 - ‖a.1 - b.1‖ / (ε : ℝ)) • (Positive.cut a ε).1 ≤ g * b.1 * g := by
    rw [sub_smul, one_smul, sub_le_iff_le_add]
    exact (sub_le_iff_le_add.mp (hraw.trans hscaled)).trans_eq (add_comm _ _)
  have hr : 0 < 1 - ‖a.1 - b.1‖ / (ε : ℝ) :=
    sub_pos.mpr ((div_lt_one hε').mpr hab)
  let r : ℝ≥0 := ⟨1 - ‖a.1 - b.1‖ / (ε : ℝ), hr.le⟩
  have htrace : (r : ℝ≥0∞) * τ (Positive.cut a ε) < ∞ := by
    rw [← τ.map_scale_all]
    apply lt_of_le_of_lt (τ.monotone (show Positive.scale r (Positive.cut a ε) ≤
        Positive.conjugate g b from by
          change (r : ℝ) • (Positive.cut a ε).1 ≤ star g * b.1 * g
          rw [hgstar]
          exact horder))
    exact τ.conjugate_finite g b hb
  by_contra hn
  have ht : τ (Positive.cut a ε) = ∞ := not_lt_top_iff.mp hn
  rw [ht, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt (show (0 : ℝ≥0) < r from hr)))] at htrace
  exact lt_irrefl _ htrace

end
namespace ExtendedTrace
section

@[simp] lemma scale_apply (r : ℝ≥0) (τ : ExtendedTrace A) (a : Positive A) :
    τ.scale r a = (r : ℝ≥0∞) * τ a := rfl

end
end ExtendedTrace

end TraceConeClassification
end
end OAI

namespace OAI

noncomputable section
open Filter Topology Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section

lemma residual_norm_bound {x b e : A} (hb : 0 ≤ b)
    (hxb : star x * x ≤ b) (he : IsSelfAdjoint e) (he1 : ‖e‖ ≤ 1) :
    ‖x - x * e‖ ^ 2 ≤ 2 * ‖b - e * b‖ := by
  have heS : star e = e := he.star_eq
  have hr : 0 ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_nonneg_iff (A := A)]
    have hn := star_left_conjugate_nonneg (Unitization.inr_nonneg_iff.mpr hb) (1 - (e : A⁺¹))
    convert hn using 1
    all_goals try with_reducible_and_instances rfl
    simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, heS]
    noncomm_ring
  have hle : star (x - x * e) * (x - x * e) ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_le_inr_iff]
    have hh := star_left_conjugate_le_conjugate
      (inr_le_inr_iff.mpr hxb) (1 - (e : A⁺¹))
    convert hh using 1 <;>
      simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, star_mul, heS] <;>
      noncomm_ring
  calc
    ‖x - x * e‖ ^ 2 = ‖star (x - x * e) * (x - x * e)‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ ≤ ‖b - e * b - b * e + e * b * e‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
    _ = ‖(b - e * b) - (b - e * b) * e‖ := by congr 1; noncomm_ring
    _ ≤ ‖b - e * b‖ + ‖(b - e * b) * e‖ := norm_sub_le _ _
    _ ≤ ‖b - e * b‖ + ‖b - e * b‖ * ‖e‖ := add_le_add_right (norm_mul_le _ _) _
    _ ≤ 2 * ‖b - e * b‖ := by nlinarith [norm_nonneg (b - e * b)]

lemma closed_ideal_mem_of_square_le
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    {x b : A} (hb : 0 ≤ b) (hxb : star x * x ≤ b) (hbI : b ∈ I) : x ∈ I := by
  let : IsClosed (I : Set A) := hI
  let : PartialOrder I := CStarAlgebra.spectralOrder I
  let : StarOrderedRing I := CStarAlgebra.spectralOrderedRing I
  let l := CStarAlgebra.approximateUnit I
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit I
  have : l.NeBot := hl.toIsApproximateUnit.neBot
  have hbt : Tendsto (fun e : I => (e : A) * b) l (𝓝 b) := by
    have h := hl.tendsto_mul_right (⟨b, hbI⟩ : I)
    exact continuous_subtype_val.tendsto _ |>.comp h
  have hzero : Tendsto (fun e : I => 2 * ‖b - (e : A) * b‖) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := b)).sub hbt).norm.const_mul (2 : ℝ))
  have hsq : Tendsto (fun e : I => ‖x - x * (e : A)‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hzero
    filter_upwards [hl.eventually_isSelfAdjoint, hl.eventually_norm] with e he he1
    exact residual_norm_bound hb hxb (he.map (NonUnitalStarSubalgebraClass.subtype I)) he1
  have hn : Tendsto (fun e : I => ‖x - x * (e : A)‖) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hxlim : Tendsto (fun e : I => x * (e : A)) l (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hn
  exact hI.mem_of_tendsto hxlim (Eventually.of_forall fun e => hleft x e e.2)

end
namespace ExtendedTrace
section
variable (τ : ExtendedTrace A)

lemma positive_mem_finiteIdeal_of_finite (a : Positive A) (ha : τ a < ∞) :
    a.1 ∈ τ.finiteIdeal := by
  have hs : CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra := by
    have heq : Positive.starMul (CFC.sqrt a.1) = a := by
      apply Subtype.ext
      dsimp [Positive.starMul]
      rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
    change τ (Positive.starMul (CFC.sqrt a.1)) < ∞
    rwa [heq]
  have hm : CFC.sqrt a.1 * CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra :=
    τ.finiteSquareAlgebra.mul_mem hs hs
  rw [CFC.sqrt_mul_sqrt_self _ a.2] at hm
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ hm

lemma finiteIdeal_le_iff (J : NonUnitalStarSubalgebra ℂ A)
    (hJ : IsClosed (J : Set A))
    (hleft : ∀ (x y : A), y ∈ J → x * y ∈ J)
    (_hright : ∀ (x y : A), x ∈ J → x * y ∈ J) :
    τ.finiteIdeal ≤ J ↔ ∀ a : Positive A, τ a < ∞ → a.1 ∈ J := by
  constructor
  · intro h a ha
    exact h (τ.positive_mem_finiteIdeal_of_finite a ha)
  · intro h
    apply NonUnitalStarSubalgebra.topologicalClosure_minimal _ (ht := hJ)
    intro x hx
    exact closed_ideal_mem_of_square_le J hJ hleft (star_mul_self_nonneg x) le_rfl
      (h (Positive.starMul x) hx)

lemma finite_positive_dense (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) :
    ∃ b : ℕ → Positive A, (∀ n, τ (b n) < ∞) ∧ Tendsto b atTop (𝓝 a) := by
  let : IsClosed (τ.finiteIdeal : Set A) := τ.isClosed_finiteIdeal
  have hs : CFC.sqrt a.1 ∈ τ.finiteIdeal := by
    rw [CFC.sqrt_eq_real_sqrt _ a.2]
    exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt ha
  change CFC.sqrt a.1 ∈ closure (τ.finiteSquareAlgebra : Set A) at hs
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hs
  refine ⟨fun n => Positive.starMul (x n), hx, ?_⟩
  have hc : Continuous (fun x : A => Positive.starMul x) := by
    unfold Positive.starMul
    fun_prop
  have heq : Positive.starMul (CFC.sqrt a.1) = a := by
    apply Subtype.ext
    dsimp [Positive.starMul]
    rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
  simpa only [heq, Function.comp_def] using (hc.tendsto _).comp hlim

lemma positive_mem_finiteIdeal_iff_cuts (a : Positive A) :
    a.1 ∈ τ.finiteIdeal ↔ ∀ (ε : ℝ≥0), 0 < ε → τ (Positive.cut a ε) < ∞ := by
  constructor
  · intro ha ε hε
    obtain ⟨b, hb, ht⟩ := τ.finite_positive_dense a ha
    have ht' : Tendsto (fun n => (b n).1) atTop (𝓝 a.1) := tendsto_subtype_rng.mp ht
    have hnear : ∀ᶠ n in atTop, ‖a.1 - (b n).1‖ < ε := by
      have hnorm : Tendsto (fun n => ‖a.1 - (b n).1‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := a.1)).sub ht').norm
      exact hnorm.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))
    obtain ⟨n, hn⟩ := hnear.exists
    exact trace_cut_finite_of_near_finite τ a (b n) ε hε hn (hb n)
  · intro h
    apply τ.isClosed_finiteIdeal.mem_of_tendsto
      ((continuous_subtype_val.tendsto a).comp (Positive.tendsto_cut_reciprocal a))
    exact Eventually.of_forall fun n =>
      τ.positive_mem_finiteIdeal_of_finite _ (h (1 / (n + 1)) (by positivity))

end
end ExtendedTrace

section

lemma tendsto_scale_zero_of_finite (τ : ExtendedTrace A) (a : Positive A)
    (ha : τ a < ∞) :
    Tendsto (fun r : ℝ≥0 => τ.scale r a) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((ENNReal.continuous_mul_const ha.ne).comp ENNReal.continuous_coe).tendsto
    (0 : ℝ≥0)
  simpa only [ExtendedTrace.scale_apply, Function.comp_def, ENNReal.coe_zero, zero_mul] using
    ht.mono_left nhdsWithin_le_nhds

open Classical in
theorem finite_domain_ideal_and_scalar_limit (τ : ExtendedTrace A) :
    ∃ I : NonUnitalStarSubalgebra ℂ A,
      IsClosed (I : Set A) ∧
      (∀ (x y : A), y ∈ I → x * y ∈ I) ∧
      (∀ (x y : A), x ∈ I → x * y ∈ I) ∧
      (∀ J : NonUnitalStarSubalgebra ℂ A, IsClosed (J : Set A) →
        (∀ (x y : A), y ∈ J → x * y ∈ J) →
        (∀ (x y : A), x ∈ J → x * y ∈ J) →
        (I ≤ J ↔ ∀ a : Positive A, τ a < ∞ → a.1 ∈ J)) ∧
      (∀ a : Positive A, a.1 ∈ I ↔
        ∀ (ε : ℝ≥0), 0 < ε → τ (Positive.cut a ε) < ∞) ∧
      ∃ ω : ExtendedTrace A,
        (∀ a : Positive A, ω a = if a.1 ∈ I then 0 else ∞) ∧
        CanonicalConvergence A (𝓝[>] (0 : ℝ≥0)) (fun r => τ.scale r) ω := by
  let I := τ.finiteIdeal
  have hl : ∀ (x y : A), y ∈ I → x * y ∈ I :=
    fun x _ hy => τ.mul_mem_finiteIdeal_left x hy
  have hr : ∀ (x y : A), x ∈ I → x * y ∈ I :=
    fun _ y hx => τ.mul_mem_finiteIdeal_right hx y
  obtain ⟨ω, hω⟩ := closed_ideal_weight_exists I τ.isClosed_finiteIdeal hl hr
  refine ⟨I, τ.isClosed_finiteIdeal, hl, hr, τ.finiteIdeal_le_iff,
    τ.positive_mem_finiteIdeal_iff_cuts, ω, hω, ?_⟩
  intro a ε hε
  rw [hω a]
  by_cases ha : a.1 ∈ I
  · simp only [ha, ite_true, if_true]
    constructor
    · have hc := (τ.positive_mem_finiteIdeal_iff_cuts a).mp ha ε hε
      exact le_of_eq (tendsto_scale_zero_of_finite τ _ hc).limsup_eq
    · exact bot_le
  · simp only [ha, ite_false, if_false]
    refine ⟨le_top, ?_⟩
    have ht : τ a = ∞ := by
      by_contra ht
      exact ha (τ.positive_mem_finiteIdeal_of_finite a (lt_top_iff_ne_top.mpr ht))
    have he : (fun r : ℝ≥0 => τ.scale r a) =ᶠ[𝓝[>] 0] (fun _ => ∞) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [ExtendedTrace.scale_apply, ht]
      exact ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt hr))
    have hlim : Tendsto (fun r : ℝ≥0 => τ.scale r a) (𝓝[>] 0) (𝓝 ∞) :=
      tendsto_const_nhds.congr' he.symm
    exact le_of_eq hlim.liminf_eq.symm

end
end TraceConeClassification
end
end OAI

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
section

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

@[simp] theorem zero_apply (a : Positive A) : (zero : ExtendedTrace A) a = 0 := rfl

end
end ExtendedTrace

namespace ClosedIdeal
section

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

lemma weight_injective : Function.Injective (weight : ClosedIdeal A → ExtendedTrace A) := by
  intro I J h
  apply Subtype.ext
  simpa only [finiteIdeal_weight] using congrArg ExtendedTrace.finiteIdeal h

end
end ClosedIdeal

namespace ExtendedTrace
section

end
end ExtendedTrace

section

theorem canonicalConvergence_unique {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) {τ σ : ExtendedTrace A}
    (hτ : CanonicalConvergence A l f τ) (hσ : CanonicalConvergence A l f σ) : τ = σ := by
  have hle {ρ κ : ExtendedTrace A} (hρ : CanonicalConvergence A l f ρ)
      (hκ : CanonicalConvergence A l f κ) (a : Positive A) : ρ a ≤ κ a := by
    rw [trace_eq_iSup_positive_cuts A ρ a]
    apply iSup_le
    intro ε
    apply iSup_le
    intro hε
    exact ((hρ (Positive.cut a ε) 1 (by norm_num)).2.trans liminf_le_limsup).trans
      (hκ a ε hε).1
  exact ExtendedTrace.ext fun a => le_antisymm (hle hτ hσ a) (hle hσ hτ a)

end
section
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma canonicalConvergence_map_iff {ι κ : Type*} (l : Filter ι) (g : ι → κ)
    (f : κ → ExtendedTrace A) (σ : ExtendedTrace A) :
    CanonicalConvergence A (map g l) f σ ↔ CanonicalConvergence A l (f ∘ g) σ := by
  simp only [CanonicalConvergence, ← limsup_comp, ← liminf_comp, Function.comp_def]

lemma PreservesCanonicalConvergence.net {f : ExtendedTrace A → ExtendedTrace B}
    (hf : PreservesCanonicalConvergence f) {ι : Type*} (l : Filter ι)
    (g : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : CanonicalConvergence A l g σ) :
    CanonicalConvergence B l (f ∘ g) (f σ) := by
  apply (canonicalConvergence_map_iff l g f (f σ)).mp
  apply hf
  apply (canonicalConvergence_map_iff l g id σ).mpr
  exact h

end
namespace ExtendedTrace
section

theorem scale_zero_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A (𝓝[>] (0 : ℝ≥0)) (fun r => τ.scale r) τ.finIdeal.weight := by
  obtain ⟨I, hI, hl, hr, hu, _, ω, hω, hc⟩ := finite_domain_ideal_and_scalar_limit τ
  have he : I = τ.finiteIdeal := by
    apply le_antisymm
    · apply (hu τ.finiteIdeal τ.isClosed_finiteIdeal
        (fun x _ hy => τ.mul_mem_finiteIdeal_left x hy)
        (fun _ y hx => τ.mul_mem_finiteIdeal_right hx y)).mpr
      exact τ.positive_mem_finiteIdeal_of_finite
    · apply (τ.finiteIdeal_le_iff I hI hl hr).mpr
      exact (hu I hI hl hr).mp le_rfl
  have hωeq : ω = τ.finIdeal.weight := by
    apply ext
    intro a
    rw [hω, ClosedIdeal.weight_apply, he]
    rfl
  rwa [hωeq] at hc

lemma scale_zero (τ : ExtendedTrace A) : τ.scale 0 = zero := by
  apply ext
  intro a
  simp only [scale_apply, ENNReal.coe_zero, zero_mul, zero_apply]

end
end ExtendedTrace

namespace TraceConeEquiv
section
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (F : TraceConeEquiv A B)

lemma map_scale_all (r : ℝ≥0) (τ : ExtendedTrace A) :
    F.toEquiv (τ.scale r) = (F.toEquiv τ).scale r := by
  by_cases hr : r = 0
  · subst r
    rw [ExtendedTrace.scale_zero, ExtendedTrace.scale_zero, F.map_zero]
  · exact F.map_scale r (pos_iff_ne_zero.mpr hr) τ

lemma idealOrderIso_weight (I : ClosedIdeal A) :
    (F.idealOrderIso I).weight = F.toEquiv I.weight :=
  closedIdealEquivOfAdditive_weight F.toEquiv F.map_add I

theorem idealOrderIso_finIdeal_oai (τ : ExtendedTrace A) :
    F.idealOrderIso τ.finIdeal = (F.toEquiv τ).finIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net (𝓝[>] (0 : ℝ≥0))
    (fun r => τ.scale r) τ.finIdeal.weight τ.scale_zero_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_zero_limit

end
end TraceConeEquiv

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_finIdeal_oai := @OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_finIdeal_oai
