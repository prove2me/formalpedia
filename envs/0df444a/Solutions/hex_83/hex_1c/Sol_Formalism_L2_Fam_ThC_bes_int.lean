-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.bes_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:53.81742+00:00
-- url     : https://prove2.me/submissions/05e23763-5c39-434a-9854-448a0c144ac3

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_e7.hex_68.Thm_Formalism_L2_Fam_ThC_embC_spec
import Theorems.hex_92.hex_a1.Thm_Formalism_L2_Fam_ThC_mem_afC
import Theorems.hex_3c.hex_4d.Thm_Formalism_L2_Fam_ThC_mem_cuspC
import Theorems.hex_73.hex_d6.Thm_Formalism_L2_Fam_ThC_pairC_spec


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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (G : FormGaps D) (P : PerGaps ψ) (d : BesDat A B ι) (h : EmbCond B A ι ∧ ∃ p, NPair d p) (φ : afC D A)
    (F : cuspC D B) : IntegrableOn
      (fun x => star ((projC A φ).1.1 x) * besIn ψ d h.2.choose F.1.1 (embC h.1 x * (d.y : GA D B))) (pairC A).2 (pairC A).1 :=
  P.int2 A B ι d h.1.1 _ h.2.choose_spec _ (embC_spec h.1) _ _ (pairC_spec G.volEx A).1 (pairC_spec G.volEx A).2.1 _ _
    ((mem_afC G.add).1 (projC A φ).1.2) ((mem_cuspC G.add G.cuspInt).1 (projC A φ).2)
    ((mem_afC G.add).1 F.1.2) ((mem_cuspC G.add G.cuspInt).1 F.2)
end Formalism.L2.Fam.ThC
