-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.eqOn_continuedLFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:58:43.460487+00:00
-- url     : https://prove2.me/submissions/0c805b5a-f8d1-4ca6-911b-fc0874792164

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_f1.hex_62.Thm_GroundTheory_Global_DirichletHecke_LFunction_heckeCharacter
import Theorems.hex_4d.hex_9a.Thm_GroundTheory_Global_HeckeCharacter_continuedLFunction_eq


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
theorem _root_.solution (hχ : χ.IsPrimitive) {U : Set ℂ} (hU : IsOpen U)
    (hpc : IsPreconnected U) (h2 : (2 : ℂ) ∈ U)
    (hH : DifferentiableOn ℂ (heckeCharacter χ).continuedLFunction U)
    (hD : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U) :
    Set.EqOn (heckeCharacter χ).continuedLFunction (DirichletCharacter.LFunction χ) U := by
  refine (hH.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hD.analyticOnNhd hU) hpc h2 ?_
  have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hopen] with s hs
  rw [HeckeCharacter.continuedLFunction_eq _ hs, LFunction_heckeCharacter χ hχ hs]
end GroundTheory.Global.DirichletHecke
