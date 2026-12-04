-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.a_dil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:24:22.336476+00:00
-- url     : https://prove2.me/submissions/d7dce198-f3e4-4362-878d-c3db0fc256ec

import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_SectionDilationExp
import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
import Definitions.hex_a0.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_ADil
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_af.hex_b9.Thm_P2M_PositivityTheory_SiegelWeilFormula_AStep_inFrame_dil__55ce11300b37
import Theorems.hex_aa.hex_53.Thm_PositivityTheory_SiegelWeilFormula_AStep_absE_adrU
import Theorems.hex_48.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_AStep_det_dilT
import Theorems.hex_f8.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Avac_a_mul_par
import Theorems.hex_e9.hex_93.Thm_PositivityTheory_SiegelWeilFormula_Avac_isPar_of_frame
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution {d : SD σ} (R : RD d) (w : InfinitePlace F) (i₀ : Fin d.n) (τ : ℝ) (y : GR d.n)
    (hy : IsDil (Pi.single i₀ 1) τ y) (h : d.G) : d.a (R.ι w y * h) = Real.exp (2 * τ) * d.a h ∧ 0 ≤ d.a h := by
  obtain ⟨hc, hfr⟩ : ∃ hc : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ, GlobalTheory.ThK.Dbl.inFrame d.b ((R.ι w) y) =
      Matrix.fromBlocks (↑(dilT hc w i₀ τ)) 0 0 ↑(dilT hc w i₀ (-τ)) :=
    ⟨_, inFrame_dil' R w i₀ τ y hy⟩
  obtain ⟨t, ht, hdet⟩ := PositivityTheory.SiegelWeilFormula.Avac.isPar_of_frame d (R.ι w y)
    (by rw [hfr, Matrix.toBlocks_fromBlocks₂₁])
  refine ⟨?_, ?_⟩
  · rw [PositivityTheory.SiegelWeilFormula.Avac.a_mul_par d ht h]
    congr 1
    have hdt : Matrix.GeneralLinearGroup.det t = Matrix.GeneralLinearGroup.det (dilT hc w i₀ τ) := by
      ext
      rw [hdet, hfr, Matrix.toBlocks_fromBlocks₁₁, Matrix.GeneralLinearGroup.val_det_apply]
    rw [hdt, det_dilT]
    exact absE_adrU hc w τ
  · obtain ⟨p, t', hp, k, hk, rfl⟩ := d.ok.hgt.iwa h
    rw [d.ok.hgt.val p t' hp k hk]
    exact NNReal.coe_nonneg _
end PositivityTheory.SiegelWeilFormula.AStep
