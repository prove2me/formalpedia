-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_AStep_inFrame_dil__55ce11300b37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:16.025147+00:00
-- url     : https://prove2.me/submissions/0f250675-3770-495e-bee3-ee76c3740a5b

import Definitions.hex_69.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneDilV
import Definitions.hex_bb.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_ContinuousInFrame
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_SectionDilationExp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_83.Thm_PositivityTheory_SiegelWeilFormula_AStep_inFrame_dil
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
theorem _root_.solution {d : SD σ} (R : RD d) (w : InfinitePlace F) (i₀ : Fin d.n) (τ : ℝ) (y : GR d.n)
    (hy : IsDil (Pi.single i₀ 1) τ y) :
    inFrame d.b (R.ι w y) = Matrix.fromBlocks (dilT d.cm w i₀ τ).1 0 0 (dilT d.cm w i₀ (-τ)).1 := by
  rw [inFrame_dil R w i₀ τ y hy]
  show _ = Matrix.fromBlocks (Matrix.diagonal fun j => dilV d.cm w i₀ τ (Sum.inl j)) 0 0
    (Matrix.diagonal fun j => dilV d.cm w i₀ (-τ) (Sum.inl j))
  rw [Matrix.fromBlocks_diagonal]
  congr 1
end PositivityTheory.SiegelWeilFormula.AStep
