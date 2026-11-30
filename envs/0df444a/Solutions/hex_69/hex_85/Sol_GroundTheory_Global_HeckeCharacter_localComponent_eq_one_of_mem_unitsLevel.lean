-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.localComponent_eq_one_of_mem_unitsLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:44.0666+00:00
-- url     : https://prove2.me/submissions/56cd3bc4-870a-4056-8ef3-9971656e72aa

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_a2.hex_43.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsSingle_mem_finiteLevel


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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)}
    {u : (v.adicCompletion K)ˣ} (hu : u ∈ unitsLevel v (multiplicity v.asIdeal χ.conductor)) :
    χ.localComponent v u = 1 := by
  have h1 : finiteUnitsSingle v u ∈ idealLevel χ.conductor :=
    finiteUnitsSingle_mem_finiteLevel (n := fun w ↦ multiplicity w.asIdeal χ.conductor) hu
  have h2 := χ.map_idealLevel_conductor_le_ker (Subgroup.mem_map_of_mem ofFinite h1)
  rw [MonoidHom.mem_ker, ofFinite_finiteUnitsSingle] at h2
  exact h2
end GroundTheory.Global.HeckeCharacter
