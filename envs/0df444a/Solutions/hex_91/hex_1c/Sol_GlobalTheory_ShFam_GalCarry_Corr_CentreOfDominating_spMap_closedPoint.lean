-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating.spMap_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:44.617632+00:00
-- url     : https://prove2.me/submissions/49bd4ee0-1928-43f6-96c0-a536cf1407da

import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelation
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating
namespace GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating
theorem _root_.solution {W : Type} [CommRing W] [IsLocalRing W] {Ω : Type} [Field Ω] (r : W →+* Ω)
    (hr : RingHom.ker r = IsLocalRing.maximalIdeal W) :
    (spMap r) (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint W := by
  have : IsLocalHom r := ⟨fun a ha => by
    by_contra h
    have hm : a ∈ IsLocalRing.maximalIdeal W := h
    rw [← hr, RingHom.mem_ker] at hm
    rw [hm] at ha
    exact not_isUnit_zero ha⟩
  exact IsLocalRing.comap_closedPoint r
end GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating
