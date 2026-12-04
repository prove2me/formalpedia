-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.section_dilation_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:24.001779+00:00
-- url     : https://prove2.me/submissions/abf6c3d7-18f6-401b-95b2-8a74d80a199b

import Definitions.hex_69.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneDilV
import Definitions.hex_bb.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_ContinuousInFrame
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_SectionDilationExp
import Theorems.hex_c0.hex_23.Thm_PositivityTheory_SiegelWeilFormula_AStep_l_eq_T_zero
import Theorems.hex_48.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_AStep_det_dilT
import Theorems.hex_af.hex_b9.Thm_P2M_PositivityTheory_SiegelWeilFormula_AStep_inFrame_dil__55ce11300b37
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_aa.hex_53.Thm_PositivityTheory_SiegelWeilFormula_AStep_absE_adrU
import Theorems.hex_18.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_AStep_chi_adrU
import Theorems.hex_14.hex_19.Thm_PositivityTheory_SiegelWeilFormula_SD_cm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution (H : Hyps) {d : SD σ} (R : RD d) (w : InfinitePlace F) (i₀ : Fin d.n) (τ : ℝ) (y : GR d.n)
    (hy : IsDil (Pi.single i₀ 1) τ y) {Φ : d.Fn} (hΦ : Φ ∈ d.sch) (h : d.G) :
    d.sec0 Φ (R.ι w y * h) = Complex.exp (τ * d.m) * d.sec0 Φ h := by
  haveI := d.cm.1
  have hφ : d.om h Φ ∈ d.sch := d.ok.dbl.weil.2.1.toIsSplitting.pres h Φ hΦ
  have hφ' : d.om (R.ι w y) (d.om h Φ) ∈ d.sch := d.ok.dbl.weil.2.1.toIsSplitting.pres _ _ hφ
  have hT := (H.tAll.2.1 F E σ d (d.om h Φ) hφ).2.1 (R.ι w y) (dilT d.cm w i₀ τ) (dilT d.cm w i₀ (-τ))
    (inFrame_dil' R w i₀ τ y hy) 0
  show d.l (d.om (R.ι w y * h) Φ) = Complex.exp (↑τ * ↑d.m) * d.l (d.om h Φ)
  rw [map_mul, Module.End.mul_apply, l_eq_T_zero d _ hφ', hT, Matrix.zero_mul, ← l_eq_T_zero d _ hφ, det_dilT]
  erw [chi_adrU d w τ]
  erw [absE_adrU d.cm w τ]
  rw [one_mul, ← Real.exp_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring
end PositivityTheory.SiegelWeilFormula.AStep
