-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.hLevX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:38.819583+00:00
-- url     : https://prove2.me/submissions/738b6dc4-c692-4b13-a7df-5c790710bf0d

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_Mem_R3_DTheta_ccp_eq
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_Mem_R3_DTheta_ioX_val
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
    (hT : TopLev R F) (b : Bool) (μ : D.what₂.Tup) :
    ∀ y : (toChainReal R F tupT hm hTop).CCX b μ, (y : (toChainReal R F tupT hm hTop).AmbX) ∈
      (toChainReal R F tupT hm hTop).CCXP b μ →
      (((toChainReal R F tupT hm hTop).ioX b μ y : (toChainReal R F tupT hm hTop).CC b μ (D.R.m - 1)) :
        (toChainReal R F tupT hm hTop).Amb (D.R.m - 1)) ∈ (toChainReal R F tupT hm hTop).CCP b μ (D.R.m - 1) := by
  intro y hy
  have hy' : y.1 ∈ LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e) := by
    rw [hTop (tupT μ)]; exact y.2
  rw [ccp_eq R F tupT hm hTop b μ (D.R.m - 1) (by omega), ioX_val R F tupT hm hTop b μ y hy']
  exact hT b (tupT μ) ⟨y.1, hy'⟩ hy
end GlobalTheory.Mem.R3.DTheta
