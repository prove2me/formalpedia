-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.coe_localChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:45:32.596947+00:00
-- url     : https://prove2.me/submissions/7be214af-6339-4f1f-978a-540ed80c7af3

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) : ((localChar χ v a : ℂˣ) : ℂ) = (χ.localComponent v a : ℂ) :=
  rfl
end GroundTheory.Automorphic.GodementSection
