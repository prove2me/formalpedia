-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.rat_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:12.363308+00:00
-- url     : https://prove2.me/submissions/94a60399-0392-4b65-95bb-0940f3af323c

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Theorems.hex_90.hex_8b.Thm_PositivityTheory_SiegelWeilFormula_Afc_rat_frame
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution {b : GL (Fin n ⊕ Fin n) E} (g : G2 σ Y) (hg : g ∈ rat2 σ Y) {A D : Matrix (Fin n) (Fin n) (AE F E)}
    (hAD : inFrame b g = Matrix.fromBlocks A 0 0 D) : ∃ A0 D0 : Matrix (Fin n) (Fin n) E, A = incM F A0 ∧ D = incM F D0 := by
  obtain ⟨G0, hG⟩ := rat_frame (b := b) g hg
  refine ⟨G0.toBlocks₁₁, G0.toBlocks₂₂, ?_, ?_⟩
  · have := congrArg Matrix.toBlocks₁₁ (hAD.symm.trans hG)
    rw [Matrix.toBlocks_fromBlocks₁₁] at this
    exact this
  · have := congrArg Matrix.toBlocks₂₂ (hAD.symm.trans hG)
    rw [Matrix.toBlocks_fromBlocks₂₂] at this
    exact this
end PositivityTheory.SiegelWeilFormula.Afc
