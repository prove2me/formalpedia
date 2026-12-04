-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.exists_eq_span_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:30:59.361488+00:00
-- url     : https://prove2.me/submissions/3a4a8c4f-a1dc-4482-a176-92d2657ab4bc

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
theorem _root_.solution (I : Ideal (𝓞 ℚ)) : ∃ m : ℕ, I = Ideal.span {(m : 𝓞 ℚ)} := by
  obtain ⟨k, hk⟩ := (IsPrincipalIdealRing.principal (I.map Rat.ringOfIntegersEquiv)).principal
  refine ⟨k.natAbs, ?_⟩
  have hI : I = (I.map Rat.ringOfIntegersEquiv).map Rat.ringOfIntegersEquiv.symm :=
    (Ideal.map_of_equiv _).symm
  rw [hI, hk, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton,
    show Rat.ringOfIntegersEquiv.symm k = (k : 𝓞 ℚ) from
      eq_intCast (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) k]
  rcases Int.natAbs_eq k with h | h
  · rw [h, Int.cast_natCast, Int.natAbs_natCast]
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, Ideal.span_singleton_neg]
end GroundTheory.Global.DirichletHecke
