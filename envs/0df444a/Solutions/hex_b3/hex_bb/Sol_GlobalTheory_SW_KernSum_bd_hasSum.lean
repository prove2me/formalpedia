-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.bd_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:40.267333+00:00
-- url     : https://prove2.me/submissions/b8c611af-09b1-4878-9249-db92f6ef05ef

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiableOn
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_SCV_differentiableOn_tsum_of_locally_normal
import Theorems.hex_a4.hex_21.Thm_GlobalTheory_SCV_hasSum_iteratedFDeriv_of_locally_normal
import Theorems.hex_11.hex_f2.Thm_GlobalTheory_SW_KernSym_polyDeriv_polyDeriv
import Theorems.hex_34.hex_65.Thm_GlobalTheory_lineDerivList_eq_iteratedFDeriv
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {σ : Type}
namespace GlobalTheory.SW.KernSum
theorem _root_.solution (P Q : MvPolynomial σ ℂ) (u : σ → W) {ι : Type} {F : ι → W × W → ℂ}
    {S : W × W → ℂ} (hF : ∀ i p, AnalyticAt ℂ (F i) p) (hS : ∀ p, HasSum (fun i => F i p) (S p))
    (hu : ∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i p, ‖p‖ ≤ R → ‖F i p‖ ≤ u i) :
    (∀ p, AnalyticAt ℂ S p) ∧ HasSum (fun i => bd P Q u (F i)) (bd P Q u S) := by
  obtain rfl : S = fun p => ∑' i, F i p := funext fun p => (hS p).tsum_eq.symm
  have hd : ∀ i, DifferentiableOn ℂ (F i) Set.univ := fun i p _ =>
    (hF i p).differentiableAt.differentiableWithinAt
  have hle : ∀ x ∈ (Set.univ : Set (W × W)), ∃ t ∈ 𝓝 x, ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ z ∈ t, ‖F i z‖ ≤ u i := fun x _ => by
    obtain ⟨u, h1, h2⟩ := hu (‖x‖ + 1)
    exact ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), u, h1,
      fun i z hz => h2 i z (mem_ball_zero_iff.1 hz).le⟩
  have ha : ∀ p, AnalyticAt ℂ (fun p => ∑' i, F i p) p := fun p =>
    SCV.analyticOnNhd_of_differentiableOn isOpen_univ
      (SCV.differentiableOn_tsum_of_locally_normal isOpen_univ hd hle) p trivial
  refine ⟨ha, ?_⟩
  simp only [bd, KernSym.polyDeriv_polyDeriv P Q u ha, KernSym.polyDeriv_polyDeriv P Q u (hF _),
    lineDerivList_eq_iteratedFDeriv (ha _), lineDerivList_eq_iteratedFDeriv (hF _ _)]
  refine hasSum_sum fun m _ => hasSum_sum fun m' _ => HasSum.mul_left _ ?_
  exact (ContinuousMultilinearMap.apply ℂ _ ℂ _).hasSum
    (SCV.hasSum_iteratedFDeriv_of_locally_normal isOpen_univ hd hle _ (Set.mem_univ 0))
end GlobalTheory.SW.KernSum
