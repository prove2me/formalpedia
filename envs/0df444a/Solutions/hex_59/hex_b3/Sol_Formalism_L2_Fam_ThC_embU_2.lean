-- Prove2me | solution 2 for Formalism.L2.Fam.ThC.embU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:43:38.588082+00:00
-- url     : https://prove2.me/submissions/e67d72ea-1797-4757-a4bc-936fde783cdc

import Definitions.hex_ef.hex_a8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCX
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel
import Theorems.hex_64.hex_a5.Thm_Formalism_L2_Fam_ThC_emb_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Inh
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
variable {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (D : D7) : EmbU D := by
  intro A B ι h g g' x a b
  have hQ : frameMat A B ι * prM A B ι + coM A B ι = 1 := add_sub_cancel _ _
  have hp : ∀ j, (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat A B ι) * A.gram).mulVec
      (fun k => coM A B ι k j) = 0 := fun j => funext fun i => congrFun (congrFun (perp_rel h) i) j
  exact Subtype.ext (Units.ext ((emb_gen (incA D) _ _ _ hQ (mt A g) (mt B x) a.1 fun j => a.2 _ (hp j)).trans
    (emb_gen (incA D) _ _ _ hQ (mt A g') (mt B x) b.1 fun j => b.2 _ (hp j)).symm))
end Formalism.L2.Fam.ThC
