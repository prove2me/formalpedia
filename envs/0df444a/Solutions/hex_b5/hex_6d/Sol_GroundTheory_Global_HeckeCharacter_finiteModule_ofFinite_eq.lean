-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteModule_ofFinite_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:01.011392+00:00
-- url     : https://prove2.me/submissions/f1466b7e-78a2-4030-b743-55f585fe47f0

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_ba.hex_9c.Thm_GroundTheory_Global_finiteModule_rpow_eq
import Theorems.hex_80.hex_ff.Thm_GroundTheory_Global_zetaWeight_eq_absNorm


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
theorem _root_.solution {b : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hpos : ∀ v, 0 ≤ ord v (ofFinite b)) :
    finiteModule (ofFinite b) =
      ((Ideal.absNorm (idealOfExponents (ordFinsupp K (ofFinite b))) : ℝ))⁻¹ := by
  have h := finiteModule_rpow_eq (ofFinite b) 1
  rw [Real.rpow_one, zetaWeight_eq_absNorm (k := ordFinsupp K (ofFinite b)) hpos,
    Real.rpow_one] at h
  exact h
end GroundTheory.Global.HeckeCharacter
