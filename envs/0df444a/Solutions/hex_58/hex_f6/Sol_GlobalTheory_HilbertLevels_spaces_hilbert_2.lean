-- Prove2me | solution 2 for GlobalTheory.HilbertLevels.spaces_hilbert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:18.507532+00:00
-- url     : https://prove2.me/submissions/f3e5ee12-7f83-4067-b0ee-7a07128008ab

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_d3.hex_51.Thm_GlobalTheory_HilbertLevels_hermE
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_HilbertLevels_isHermPos_chainReal_endSpace_tuple
import Theorems.hex_19.hex_2c.Thm_GlobalTheory_HilbertLevels_eec_le_cc
import Theorems.hex_83.hex_91.Thm_GlobalTheory_HilbertLevels_ccxp_le
import Theorems.hex_a1.hex_05.Thm_GlobalTheory_HilbertLevels_hermX
import Theorems.hex_58.hex_5b.Thm_GlobalTheory_HilbertLevels_ccp_le
import Theorems.hex_de.hex_39.Thm_GlobalTheory_HilbertLevels_hermP
import Theorems.hex_93.hex_65.Thm_GlobalTheory_HilbertLevels_holW
import Theorems.hex_84.hex_67.Thm_GlobalTheory_HilbertLevels_hermW
import Theorems.hex_bb.hex_80.Thm_GlobalTheory_HilbertLevels_hermA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HilbertLevels
namespace GlobalTheory.HilbertLevels
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : Formalism.IndefR.RecTie.TopMultH R) (hinj : ∀ i t, Function.Injective (R.extV i t)), Inputs D → R.BaseW F → let C := Formalism.IndefR.RecTie.toChainReal R F tupT hm hTop; let L := Formalism.IndefR.RecTie.toLiftReal R F tupT hm hTop hinj; (∀ b, PeterssonHilbertSpace.IsHermPos (C.EEc b) (C.ipE b) ∧ ∀ μ, C.EEc b ≤ C.CC b μ 0 ∧ C.CCXP b μ ≤ C.CCX b μ ∧ PeterssonHilbertSpace.IsHermPos (C.CCX b μ) (C.ipXP b μ) ∧ ∀ j, j ≤ D.R.m - 1 → C.CCP b μ j ≤ C.CC b μ j ∧ PeterssonHilbertSpace.IsHermPos (C.CC b μ j) (C.ipP b μ j)) ∧ (∀ b μ, PeterssonHilbertSpace.IsHermPos (C.CC b μ 0) (C.ipE b)) ∧ (∀ i, L.SW i = Mult.parW (L.W i) (L.κ i) ∧ PeterssonHilbertSpace.IsHermPos (L.Wc i) (L.ipWc i) ∧ ∀ μ, PeterssonHilbertSpace.IsHermPos (L.Amt μ i) (L.ipA μ i)) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F tupT hm hTop hinj hI hB
  exact ⟨fun b => ⟨hermE R F tupT hm hTop hI hB b, fun μ => ⟨eec_le_cc R F tupT hm hTop b μ, ccxp_le R F tupT hm hTop b μ,
      hermX R F tupT hm hTop hI hB b μ, fun j hj => ⟨ccp_le R F tupT hm hTop b μ (by omega), hermP R F tupT hm hTop hI hB b μ hj⟩⟩⟩,
    fun b μ => isHermPos_chainReal_endSpace_tuple R F tupT hm hTop hI hB b μ,
    fun i => ⟨holW R F tupT hm hTop hinj i, hermW R F tupT hm hTop hinj hI hB i, fun μ => hermA R F tupT hm hTop hinj μ i⟩⟩
end GlobalTheory.HilbertLevels
