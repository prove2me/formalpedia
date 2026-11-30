-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.adeleSingleS_apply_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:10.883035+00:00
-- url     : https://prove2.me/submissions/5279727f-ab39-4c88-ad85-811d7e3a6cb5

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise ValuativeRel
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (a : (v : S) → v.1.adicCompletion K) (w : S) :
    adeleSingleS S a w.1 = a w := by
  classical
  change (∑ v : S, finiteAdeleSingleAdd v.1 (a v)) w.1 = a w
  rw [show (∑ v : S, finiteAdeleSingleAdd v.1 (a v)) w.1 =
      ∑ v : S, (finiteAdeleSingleAdd v.1 (a v)) w.1 from
    map_sum (RestrictedProduct.evalAddMonoidHom _ w.1) _ _]
  rw [Finset.sum_eq_single w]
  · exact finiteAdeleSingleAdd_apply_self w.1 (a w)
  · intro u _ hu
    exact finiteAdeleSingleAdd_apply_of_ne (fun h ↦ hu (Subtype.ext h).symm) _
  · intro h
    exact absurd (Finset.mem_univ w) h
end GroundTheory.Automorphic.GodementSection
