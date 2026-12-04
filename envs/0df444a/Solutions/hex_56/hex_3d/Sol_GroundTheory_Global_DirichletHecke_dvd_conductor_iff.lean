-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.dvd_conductor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:25.325156+00:00
-- url     : https://prove2.me/submissions/3919b392-495e-41d4-ae25-ddb34a94a9af

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Theorems.hex_79.hex_4c.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_of_dvd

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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal ∣ (heckeCharacter χ).conductor ↔ prime v ∣ N :=
  ⟨fun h ↦ by_contra fun h' ↦ not_dvd_conductor_of_not_dvd χ h' h, dvd_conductor_of_dvd χ hχ⟩
end GroundTheory.Global.DirichletHecke
