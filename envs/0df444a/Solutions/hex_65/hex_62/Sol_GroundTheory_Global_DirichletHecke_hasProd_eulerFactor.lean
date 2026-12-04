-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.hasProd_eulerFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:59:15.040363+00:00
-- url     : https://prove2.me/submissions/05ff7d55-70ed-4205-b90f-cacf15cef79b

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_90.hex_d3.Thm_GroundTheory_Global_DirichletHecke_absNorm_asIdeal
import Theorems.hex_f3.hex_9b.Thm_GroundTheory_Global_DirichletHecke_coeff_asIdeal
import Theorems.hex_f1.hex_62.Thm_GroundTheory_Global_DirichletHecke_LFunction_heckeCharacter
import Theorems.hex_61.hex_bb.Thm_GroundTheory_Global_HeckeCharacter_LFunction_hasProd_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (1 - χ (prime v) * (prime v : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) := by
  rw [← LFunction_heckeCharacter χ hχ hs]
  convert (heckeCharacter χ).LFunction_hasProd_all hs using 3 with v
  rw [coeff_asIdeal χ hχ v, absNorm_asIdeal]
end GroundTheory.Global.DirichletHecke
