-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CptInh.spec_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:46.086348+00:00
-- url     : https://prove2.me/submissions/f4328c9b-e2e9-409b-a0b3-66c16cd465b0

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CptInh
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.CptInh
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] {x y : X} (h : x ⤳ y) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hyU, s, rfl⟩ := X.presheaf.germ_exist t
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  have e : ConcreteCategory.hom (X.presheaf.stalkSpecializes h) (ConcreteCategory.hom (X.presheaf.germ U y hyU) s) =
      ConcreteCategory.hom (X.presheaf.germ U x hxU) s := by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  have hs : s = 0 := by
    apply germ_injective_of_isIntegral X x hxU
    rw [map_zero, ← e]
    exact ht
  rw [hs, map_zero]
end GlobalTheory.CompanionTheory.Ar.CptInh
