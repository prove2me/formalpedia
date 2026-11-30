-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.finUnitAt_finUnitsSingle_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:30:32.805514+00:00
-- url     : https://prove2.me/submissions/66792e2f-fdcc-4d9c-8fd9-49b8d00c89eb

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_ff.hex_59.Thm_GroundTheory_Automorphic_GodementSection_finUnitAt_finUnitSingle_self
import Theorems.hex_1b.hex_47.Thm_GroundTheory_Automorphic_GodementSection_finUnitAt_finUnitSingle_of_ne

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
theorem _root_.solution (a : (v : S) → (v.1.adicCompletion K)ˣ) (w : S) :
    finUnitAt w.1 (finUnitsSingle S a) = a w := by
  classical
  change finUnitAt w.1 (∏ v : S, finUnitSingle v.1 (a v)) = a w
  rw [map_prod, Finset.prod_eq_single w]
  · exact finUnitAt_finUnitSingle_self w.1 (a w)
  · intro u _ hu
    exact finUnitAt_finUnitSingle_of_ne (fun h ↦ hu (Subtype.ext h).symm) _
  · intro h
    exact absurd (Finset.mem_univ w) h
end GroundTheory.Automorphic.GodementSection
