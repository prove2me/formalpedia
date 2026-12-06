-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.emb_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:22.861151+00:00
-- url     : https://prove2.me/submissions/24afe237-79c6-4653-b0d7-b6a20c38c9eb

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Theorems.hex_c5.hex_f0.Thm_Formalism_L2_Fam_ThC_emb_mat
import Theorems.hex_24.hex_48.Thm_Formalism_L2_Fam_ThC_map_aff_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
variable {D : D7}
variable {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (hι : HSpace.IsIsomEmb B A ι) {s : GA D B → GA D A}
  (hs : ∀ h, EmbRel A B ι (s h) h)
include hι hs
theorem solution {k : GA D B} (hk : k ∈ GfC B) : s k ∈ GfC A := by
  have a : infHom B k = 1 := hk
  refine Units.ext (?_ : (mt A (s k)).map (infPart D) = 1)
  rw [emb_mat hι hs]
  exact map_aff_one _ _ _ _ _ (add_sub_cancel _ _) _ (congrArg Units.val a)
