-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.absNorm_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:49:35.315352+00:00
-- url     : https://prove2.me/submissions/feaadb5c-62d9-4a22-be96-1e1f25273651

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_2c.hex_8d.Thm_GroundTheory_Global_DirichletHecke_absNorm_span_natCast
import Theorems.hex_41.hex_a2.Thm_GroundTheory_Global_DirichletHecke_asIdeal_eq_span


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
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) : Ideal.absNorm v.asIdeal = prime v := by
  rw [asIdeal_eq_span, absNorm_span_natCast]
end GroundTheory.Global.DirichletHecke
