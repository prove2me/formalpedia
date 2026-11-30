-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.continuous_awayPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:27.262914+00:00
-- url     : https://prove2.me/submissions/32fe8fec-b12a-4b46-a5bf-1af67adc9f05

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_9a.hex_bb.Thm_GroundTheory_Automorphic_GodementSection_awayPart_apply
import Theorems.hex_c6.hex_a3.Thm_GroundTheory_Automorphic_GodementSection_continuous_partAt
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (awayPart (K := K) S) := by
  have h : ⇑(awayPart (K := K) S) = fun b ↦ b * (partAt S b)⁻¹ := funext (awayPart_apply S)
  rw [h]
  exact continuous_id.mul ((continuous_partAt S).inv)
end GroundTheory.Automorphic.GodementSection
