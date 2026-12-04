-- Prove2me | solution 1 for GlobalTheory.Mem.GoodLatFree.int_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:14.018892+00:00
-- url     : https://prove2.me/submissions/979c2229-08f5-495a-8fa3-3f20ea14a1f9

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanGoodEqMj
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevel
import Theorems.hex_ab.hex_ed.Thm_GlobalTheory_Mem_GoodLatFree_mem_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GoodLatFree
namespace GlobalTheory.Mem.GoodLatFree
theorem _root_.solution {L V H : Type} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup H] [Module ℂ H] {σ : L →+* ℂ}
    {iZ : Module ℤ V} (j : V →ₛₗ[σ] H) (X : Set V) (P : Submodule ℂ H) (hX : ∀ x ∈ X, j x ∈ P) :
    ∀ v ∈ @Submodule.span ℤ V _ _ iZ X, j v ∈ P := by
  obtain rfl : iZ = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact mem_of_span j.toAddMonoidHom (fun n : ℤ => (n : ℂ)) (fun n x => by
    show j (n • x) = (n : ℂ) • j x
    rw [map_zsmul, Int.cast_smul_eq_zsmul]) P X hX
end GlobalTheory.Mem.GoodLatFree
