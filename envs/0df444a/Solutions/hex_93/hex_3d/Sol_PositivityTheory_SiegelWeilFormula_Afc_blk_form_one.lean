-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.blk_form_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:37.67011+00:00
-- url     : https://prove2.me/submissions/05d95e59-e0ec-4f49-91fd-f72a4dc9a6b4

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Theorems.hex_14.hex_24.Thm_PositivityTheory_SiegelWeilFormula_Afc_blk_form
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution {ε : ℤˣ} {A D : Matrix (Fin n) (Fin n) (AE F E)} (h1 : Aᵀ * D.map (cA σ) = 1)
    (h2 : Dᵀ * A.map (cA σ) = 1) :
    (Matrix.fromBlocks A 0 0 D)ᵀ * QA (F := F) (E := E) n ε * (Matrix.fromBlocks A 0 0 D).map (cA σ) = QA n ε := by
  rw [blk_form, h1, h2]
end PositivityTheory.SiegelWeilFormula.Afc
