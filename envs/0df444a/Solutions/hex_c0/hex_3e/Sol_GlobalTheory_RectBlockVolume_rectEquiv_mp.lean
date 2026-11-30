-- Prove2me | solution 1 for GlobalTheory.RectBlockVolume.rectEquiv_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:28.073284+00:00
-- url     : https://prove2.me/submissions/8e220663-915c-4773-a08b-ebb2d8b27f33

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_8c.hex_ff.Thm_GlobalTheory_BlockVolume_colSplit_mp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]
namespace GlobalTheory.RectBlockVolume
theorem _root_.solution (A D B C : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype C] :
    MeasurePreserving (rectEquiv (k := k) A D B C) (GlobalTheory.SplitWeil.volM ν (A ⊕ D) (B ⊕ C))
      (((GlobalTheory.SplitWeil.volM ν A B).prod (GlobalTheory.SplitWeil.volM ν A C)).prod
        ((GlobalTheory.SplitWeil.volM ν D B).prod (GlobalTheory.SplitWeil.volM ν D C))) := by
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ D => Measure.pi fun _ : B ⊕ C => ν)
  have h2 := (GlobalTheory.BlockVolume.colSplit_mp ν A B C).prod (GlobalTheory.BlockVolume.colSplit_mp ν D B C)
  exact h2.comp h1
end GlobalTheory.RectBlockVolume
