-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.pj_latHat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:50.313486+00:00
-- url     : https://prove2.me/submissions/65b3c701-ae6a-42f7-9697-55df1829b198

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {D : D7}
namespace GlobalTheory.StdFrameCong
theorem _root_.solution (V : HSp D) :
    Formalism.L2.Pj.latHat V = Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V) := by
  unfold Formalism.L2.Pj.latHat Formalism.MainNotions.StandardLattice.latHat
  congr 1
  ext z
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩
    refine ⟨a, fun v => ha v, V.frame.repr x, ?_, rfl⟩
    show ∑ i, V.frame.repr x i • V.frame i ∈ V.L0
    rwa [V.frame.sum_repr]
  · rintro ⟨a, ha, x, hx, rfl⟩
    refine ⟨a, fun v => ha v, ∑ i, x i • V.frame i, hx, ?_⟩
    funext i
    rw [V.frame.repr_sum_self]
end GlobalTheory.StdFrameCong
