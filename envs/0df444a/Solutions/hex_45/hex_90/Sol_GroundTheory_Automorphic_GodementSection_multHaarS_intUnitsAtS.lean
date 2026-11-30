-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.multHaarS_intUnitsAtS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:56.100971+00:00
-- url     : https://prove2.me/submissions/7d66198c-ab7e-48f1-8aa6-234b9a38f9af

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_88.hex_18.Thm_GroundTheory_Automorphic_GodementSection_multHaar_intUnitsAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution : multHaarS (K := K) S (intUnitsAtS S) = 1 := by
  rw [intUnitsAtS, Measure.pi_pi]
  exact Finset.prod_eq_one fun v _ ↦ multHaar_intUnitsAt v.1
end GroundTheory.Automorphic.GodementSection
