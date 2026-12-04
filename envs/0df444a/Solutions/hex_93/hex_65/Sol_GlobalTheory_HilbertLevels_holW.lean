-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.holW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:19.214813+00:00
-- url     : https://prove2.me/submissions/1bf104f1-91c7-44de-8e20-676b8a93ff67

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_12.hex_2c.Thm_GlobalTheory_ThetaFiresProbe_labE_fixed
import Theorems.hex_e8.hex_d1.Thm_GlobalTheory_ThetaFiresProbe_lab_fixed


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
open Formalism.IndefR.Lev Formalism.IndefR.RecTie Formalism.IndefR.PeterssonHilbertSpace
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (hinj : ∀ i t, Function.Injective (R.extV i t))
namespace GlobalTheory.HilbertLevels
theorem _root_.solution (i : Fin D.R.m) :
    (toLiftReal R F tupT hm hTop hinj).SW i =
      Mult.parW ((toLiftReal R F tupT hm hTop hinj).W i) ((toLiftReal R F tupT hm hTop hinj).κ i) := by
  have e : sg0 D A = D.what₂.embLL := sgAt_mk _ R.hv0
  show parAt (Wc D i) (sg0 D A) = Mult.parW (Wc D i) (kapAt (Wc D i) (sg0 D A))
  rw [e]
  funext ρ
  unfold parAt Mult.parW
  rw [GlobalTheory.ThetaFiresProbe.lab_fixed, if_pos (GlobalTheory.ThetaFiresProbe.labE_fixed ρ)]
end GlobalTheory.HilbertLevels
