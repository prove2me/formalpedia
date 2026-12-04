-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.ccp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:50:02.555846+00:00
-- url     : https://prove2.me/submissions/0f0230af-947c-46de-8f12-ff4500eae09f

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_b0.hex_cf.Thm_GlobalTheory_HilbertLevels_multT_mono
import Theorems.hex_e0.hex_09.Thm_GlobalTheory_HilbertLevels_levS_mono
import Theorems.hex_52.hex_ab.Thm_GlobalTheory_HilbertLevels_lev_datY_triv
import Theorems.hex_00.hex_e7.Thm_GlobalTheory_HilbertLevels_cc_eq
import Theorems.hex_f9.hex_65.Thm_GlobalTheory_HilbertLevels_ccp_eq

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
namespace GlobalTheory.HilbertLevels
theorem _root_.solution (b : Bool) (μ : D.what₂.Tup) {j : ℕ} (hj : j < D.R.m) :
    (toChainReal R F tupT hm hTop).CCP b μ j ≤ (toChainReal R F tupT hm hTop).CC b μ j := by
  rw [ccp_eq R F tupT hm hTop b μ hj, cc_eq R F tupT hm hTop b μ hj]
  exact multT_mono R.θ (R.MY j) (levS_mono fun x hx =>
    lev_datY_triv D.R.r D.R.t j (r_le_Y j) R.Pg (R.Q (tupT μ)) (R.levR F b) R.chi (R.xiR (tupT μ)) x hx)
end GlobalTheory.HilbertLevels
