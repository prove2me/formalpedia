-- Prove2me | solution 1 for OAI.TriangularHilbert.finite_cubic_dual
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:04:31.374517+00:00
-- url     : https://prove2.me/submissions/dd64d92d-9fa4-4100-bc7b-e0feb7cc6df0

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing
import Definitions.hex_46.hex_64.Def_OAI_Analysis_TriangularHilbert_GridCell
import Definitions.hex_16.hex_1f.Def_OAI_Analysis_TriangularHilbert_Quantization
import Definitions.hex_b1.hex_3d.Def_OAI_Analysis_TriangularHilbert_GridLine
import Definitions.hex_a4.hex_84.Def_OAI_Analysis_TriangularHilbert_BoundedBox
import Definitions.hex_4f.hex_fc.Def_OAI_Analysis_TriangularHilbert_SampledOutput
import Definitions.hex_e4.hex_6a.Def_OAI_Analysis_TriangularHilbert_CyclicSlice
import Definitions.hex_e5.hex_73.Def_OAI_Analysis_TriangularHilbert_RationalSup
import Definitions.hex_52.hex_e1.Def_OAI_Analysis_TriangularHilbert_FiniteMoment
import Definitions.hex_ce.hex_80.Def_OAI_Analysis_TriangularHilbert_SampledMoment
import Definitions.hex_41.hex_fa.Def_OAI_Analysis_TriangularHilbert_FiniteDual

open OAI OAI.TriangularHilbert
universe uι
open scoped BigOperators
lemma h43_cd_pt (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ((t:ℂ) * (starRingEnd ℂ) z / (Real.sqrt ‖z‖ : ℂ)) * z = ((t * (‖z‖ * Real.sqrt ‖z‖) : ℝ) : ℂ) ∧
    ‖(t:ℂ) * (starRingEnd ℂ) z / (Real.sqrt ‖z‖ : ℂ)‖^3 = t^3 * (‖z‖ * Real.sqrt ‖z‖) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set s := Real.sqrt ‖z‖ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn
  have hss : s * s = ‖z‖ := Real.mul_self_sqrt hn.le
  constructor
  · rw [mul_div_assoc, mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
    have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    rw [← hss]; push_cast
    field_simp
  · rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos hs0, ← hss]
    field_simp

theorem solution {ι : Type uι} [Fintype ι] (u : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {K b : ℝ} (hK : 0 < K)
    (H : ∀ f : ι → ℂ, ‖∑ i, (w i:ℂ)*f i*u i‖ ≤ K*((∑ i, w i*‖f i‖^3)+b)) :
    (∑ i, w i*(‖u i‖*Real.sqrt ‖u i‖)) ≤ 4*K*(K+1)*b := by
  set t : ℝ := 1 / (K+1) with htdef
  have ht0 : 0 < t := by positivity
  have hb : 0 ≤ b := by
    have := H (fun _ => 0)
    simp at this
    nlinarith
  set X := ∑ i, w i*(‖u i‖*Real.sqrt ‖u i‖) with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
  have hH := H (fun i => (t:ℂ) * (starRingEnd ℂ) (u i) / (Real.sqrt ‖u i‖ : ℂ))
  have e1 : (∑ i, (w i:ℂ) * ((t:ℂ) * (starRingEnd ℂ) (u i) / (Real.sqrt ‖u i‖ : ℂ)) * u i) = ((t * X : ℝ) : ℂ) := by
    rw [hX, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, (h43_cd_pt (u i) t ht0.le).1]; push_cast; ring
  have e2 : (∑ i, w i * ‖(t:ℂ) * (starRingEnd ℂ) (u i) / (Real.sqrt ‖u i‖ : ℂ)‖^3) = t^3 * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(h43_cd_pt (u i) t ht0.le).2]; ring
  rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hH
  -- hH : t * X ≤ K * (t^3 * X + b)
  have hK1 : 0 < K + 1 := by linarith
  have htK : t * (K+1) = 1 := by rw [htdef]; field_simp
  have h1 : X * (K+1)^2 ≤ K * X + K * b * (K+1)^3 := by
    have := mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ) ≤ (K+1)^3)
    have e : (K+1)^3 * (t * X) = X * (K+1)^2 * (t*(K+1)) := by ring
    have e' : (K+1)^3 * (K * (t^3 * X + b)) = K * X * (t*(K+1))^3 + K * b * (K+1)^3 := by ring
    rw [e, e', htK] at this
    simpa using this
  have h2 : 3/4 * (K+1)^2 * X ≤ X * (K+1)^2 - K * X := by nlinarith [sq_nonneg (K-1)]
  have h3 : 3/4 * (K+1)^2 * X ≤ K * b * (K+1)^3 := by linarith
  have h4 : X ≤ 4/3 * K * b * (K+1) := by
    have hpos : 0 < (K+1)^2 := by positivity
    have : (K+1)^2 * X ≤ (K+1)^2 * (4/3 * K * b * (K+1)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  nlinarith [mul_nonneg (mul_nonneg hK.le hb) hK1.le]

