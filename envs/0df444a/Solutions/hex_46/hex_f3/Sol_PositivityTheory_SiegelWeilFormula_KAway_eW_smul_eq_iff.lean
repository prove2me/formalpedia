-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.eW_smul_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:42.600207+00:00
-- url     : https://prove2.me/submissions/abd5716e-0a7f-45b6-ab93-b2d15866b48b

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_2d.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_OmSch
import Definitions.hex_13.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwStep
import Theorems.hex_5c.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_KAway_cw_eW_self
import Theorems.hex_3c.hex_69.Thm_PositivityTheory_SiegelWeilFormula_KAway_cw_eW_ne
import Theorems.hex_2b.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_KAway_finOne_eW_smul
import Theorems.hex_0f.hex_8c.Thm_PositivityTheory_SiegelWeilFormula_Place_cw_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (w : InfinitePlace F) {p q : Type} (M M' : Matrix p q (AE F E)) :
    eW w • M = eW w • M' ↔ d.cw w M = d.cw w M' := by
  constructor
  · intro h
    rw [← cw_eW_self d w M, h, cw_eW_self]
  · intro h
    apply Place.cw_ext d
    · intro w'
      by_cases hw : w' = w
      · subst hw
        rw [cw_eW_self, cw_eW_self, h]
      · rw [cw_eW_ne d hw, cw_eW_ne d hw]
    · rw [finOne_eW_smul, finOne_eW_smul]
end PositivityTheory.SiegelWeilFormula.KAway
