-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTestFun_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:39.546525+00:00
-- url     : https://prove2.me/submissions/a5957862-c1c3-45f4-9e41-d4d23960d053

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_04.hex_c1.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_zero
import Theorems.hex_f0.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_hasFiniteMulSupport_finiteTest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {x : FiniteAdeleRing (𝓞 K) K} {v : HeightOneSpectrum (𝓞 K)}
    (hx : 1 < Valued.v (x v)) : χ.finiteTestFun x = 0 :=
  finprod_eq_zero _ v (χ.finiteTest_eq_zero hx) (χ.hasFiniteMulSupport_finiteTest x)
end GroundTheory.Global.HeckeCharacter
