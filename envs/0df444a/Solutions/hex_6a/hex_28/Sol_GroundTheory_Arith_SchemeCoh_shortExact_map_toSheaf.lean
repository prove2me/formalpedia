-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.shortExact_map_toSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:43.997338+00:00
-- url     : https://prove2.me/submissions/9a60895e-9018-47e1-9386-e8062f26badb

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Theorems.hex_a3.hex_33.Thm_GroundTheory_Arith_SchemeCoh_epi_toSheaf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)}
    (hS : S.ShortExact) : (S.map (SheafOfModules.toSheaf X.ringCatSheaf)).ShortExact := by
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (SheafOfModules.toSheaf X.ringCatSheaf)).1 inferInstance S hS
  have := h.2
  have := hS.epi_g
  have : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map S.g) := epi_toSheaf_map S.g
  exact ShortComplex.ShortExact.mk' h.1 (by assumption) (by assumption)
end GroundTheory.Arith.SchemeCoh
