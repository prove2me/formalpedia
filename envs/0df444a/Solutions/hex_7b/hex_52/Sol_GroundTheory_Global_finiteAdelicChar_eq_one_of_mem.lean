-- Prove2me | solution 1 for GroundTheory.Global.finiteAdelicChar_eq_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:48.998568+00:00
-- url     : https://prove2.me/submissions/66fa6dd0-c33e-4df2-a393-b03ec22b7f52

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_3d.hex_62.Thm_GroundTheory_Global_finiteAdelicChar_apply
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {x : 𝔸ᶠ[K]} (hx : x ∈ finiteInvDifferent K) :
    finiteAdelicChar K x = 1 := by
  rw [finiteAdelicChar_apply, adelicChar_of_mem_invDifferentAdeles
    (mem_invDifferentAdeles.mpr (by rw [finiteAdeleInr_snd]; exact hx)),
    finiteAdeleInr_fst, map_zero, neg_zero, AddChar.map_zero_eq_one]
end GroundTheory.Global
