-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.mem_units_iff_ord_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:08.532574+00:00
-- url     : https://prove2.me/submissions/51cd5d23-5a3d-4b5b-adc0-51100eaf18c9

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_76.hex_05.Thm_GroundTheory_Automorphic_GodementSection_mem_units_adicCompletionIntegers_iff
import Theorems.hex_55.hex_61.Thm_GroundTheory_Global_HeckeCharacter_valued_eq_exp_ord
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent



set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units ↔
      ord v (ofFinite b) = 0 := by
  rw [mem_units_adicCompletionIntegers_iff, coe_finiteComponent,
    HeckeCharacter.valued_eq_exp_ord b v, ← WithZero.exp_zero, WithZero.exp_inj]
  omega
end GroundTheory.Automorphic.GodementSection
