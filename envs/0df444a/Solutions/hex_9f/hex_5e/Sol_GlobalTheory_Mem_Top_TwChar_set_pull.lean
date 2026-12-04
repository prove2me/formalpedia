-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TwChar.set_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:17.368837+00:00
-- url     : https://prove2.me/submissions/57aeb320-6bfa-4321-8667-b5fc3a75dbd0

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_7b.hex_eb.Thm_GlobalTheory_Mem_Top_TwChar_plUnder_surjective
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
variable {B B' : Base}
namespace GlobalTheory.Mem.Top.TwChar
theorem _root_.solution (h : Enl B B') (T : TwDat B) (f : Fr B.toPre) :
    HEq ((pull h T).set (tr h.1 Fr f)) (T.set f) := by
  have key : ∀ (P : Pre) (e : P = B.toPre) (a : B'.places.Pl → HChar P.host.E),
      (∀ w, a w = (if B'.places.resChar w = P.host.pde then (tr e Fr f).del' else (tr e Fr f).del) *
        tr e (fun P => HChar P.host.E) (T.psi (plUnder h w))) →
      HEq ({1, (tr e Fr f).del, (tr e Fr f).del'} ∪ Set.range a : Set (HChar P.host.E)) (T.set f) := by
    intro P e a ha
    subst e
    have : a = T.xiTw f ∘ plUnder h := funext fun w => by
      rw [ha, ← resChar_plUnder h]
      rfl
    rw [this, (plUnder_surjective h).range_comp]
    rfl
  exact key B'.toPre h.1 _ fun _ => rfl
end GlobalTheory.Mem.Top.TwChar
