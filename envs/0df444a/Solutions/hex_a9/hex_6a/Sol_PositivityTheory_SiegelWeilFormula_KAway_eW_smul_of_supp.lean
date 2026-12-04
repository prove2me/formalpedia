-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.eW_smul_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:48:55.479636+00:00
-- url     : https://prove2.me/submissions/fce4332a-dca8-46e3-99cc-63a38ff93f95

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_2d.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_OmSch
import Definitions.hex_13.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwStep
import Theorems.hex_5c.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_KAway_cw_eW_self
import Theorems.hex_3c.hex_69.Thm_PositivityTheory_SiegelWeilFormula_KAway_cw_eW_ne
import Theorems.hex_2b.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_KAway_finOne_eW_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
theorem _root_.solution {w : InfinitePlace F} {p q : Type} {Z : Matrix p q (AE F E)}
    (hZ : ∀ w', w' ≠ w → d.cw w' Z = 0) (hf : finOne F • Z = 0) : eW w • Z = Z := by
  apply Place.cw_ext d
  · intro w'
    by_cases hw : w' = w
    · subst hw
      rw [cw_eW_self]
    · rw [cw_eW_ne d hw, hZ w' hw]
  · rw [finOne_eW_smul, hf]
end PositivityTheory.SiegelWeilFormula.KAway
