-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.totH_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:34:49.168438+00:00
-- url     : https://prove2.me/submissions/a866d73d-3096-479e-8f1c-21a3ba16d400

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F} {n : ℕ} (c : Tot F n)
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {a q : ℕ} (h : a + 1 + q = n + 1) :
    totH F n c ⟨(a + 1, q), h⟩ = dH F a q (c ⟨(a, q), by omega⟩) := rfl
end GlobalTheory.HodgeCoh
