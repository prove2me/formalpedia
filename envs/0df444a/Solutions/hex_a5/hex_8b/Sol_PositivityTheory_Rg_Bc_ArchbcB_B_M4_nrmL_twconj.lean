-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.nrmL_twconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:52.575423+00:00
-- url     : https://prove2.me/submissions/495df509-9d37-4043-bd0e-d8365e5a7dcf

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_2f.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_NrmTwconjPf
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ed.hex_c4.Thm_GlobalTheory_BCT_TwistInvol_thL_involutive
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (w : Pl E) (hw : ¬ IsSplitAt w) (a : ℕ) (g δ : GLw a w) :
    nrmL a w (g⁻¹ * δ * thL a w g) = g⁻¹ * nrmL a w δ * g := by
  have ht : ∀ y : GLw a w, nrmL a w y = y * thL a w y := fun y => by
    unfold nrmL thL
    rw [if_neg hw, if_neg hw]
  rw [ht, ht, map_mul, map_mul, map_inv, GlobalTheory.BCT.TwistInvol.thL_involutive]
  group
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
