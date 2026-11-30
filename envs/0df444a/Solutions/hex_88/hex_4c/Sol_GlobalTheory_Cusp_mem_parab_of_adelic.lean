-- Prove2me | solution 1 for GlobalTheory.Cusp.mem_parab_of_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:59:26.974228+00:00
-- url     : https://prove2.me/submissions/ff745e08-d33c-49be-b123-46aacb8d3567

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_Cusp_act_mapH
import Theorems.hex_bb.hex_fa.Thm_GlobalTheory_Cusp_mem_extSub_of_adelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.AdelicU
variable {hc : CMData F E} {V : HSpace E} {A B W : Submodule E V.V} {g : GAd hc.sig V.gram}
namespace GlobalTheory.Cusp
theorem _root_.solution (h : ∀ w, projArch hc.sig V.gram w g ∈ parab hc V w.Completion W)
    (h' : ∀ v, proj hc.sig V.gram v g ∈ parab hc V (Fv F v) W) : g ∈ parab hc V (AF F) W :=
  mem_parab.2 fun x hx => mem_extSub_of_adelic
    (fun w => by rw [← act_mapH, mapVec_coordR]; exact mem_parab.1 (h w) x hx)
    fun v => by rw [← act_mapH, mapVec_coordR]; exact mem_parab.1 (h' v) x hx
end GlobalTheory.Cusp
