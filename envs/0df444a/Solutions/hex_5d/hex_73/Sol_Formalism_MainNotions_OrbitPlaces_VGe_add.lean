-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.VGe.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:52.19437+00:00
-- url     : https://prove2.me/submissions/334f06c8-790d-4101-a206-adcf475c2a19

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_1b.hex_a2.Thm_Formalism_MainNotions_OrbitPlaces_VGe_torsion_combination_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
  {Λ : Submodule (𝓞 D.what₂.LL) V}
namespace Formalism.MainNotions.OrbitPlaces
namespace VGe
theorem _root_.solution {s : ℝ} {y1 y2 : V} (h1 : VGe D w Λ y1 s) (h2 : VGe D w Λ y2 s) : VGe D w Λ (y1 + y2) s := by
  obtain ⟨a1, z1, hz1, rfl, ha1⟩ := h1
  obtain ⟨a2, z2, hz2, rfl, ha2⟩ := h2
  by_cases n1 : a1 = 0
  · subst n1; rw [zero_smul, zero_add]; exact ⟨a2, z2, hz2, rfl, ha2⟩
  by_cases n2 : a2 = 0
  · subst n2; rw [zero_smul, add_zero]; exact ⟨a1, z1, hz1, rfl, ha1⟩
  have v1 := ha1.resolve_left n1
  have v2 := ha2.resolve_left n2
  rcases le_total (vAdd (D.plEq w) a1) (vAdd (D.plEq w) a2) with h | h
  · exact VGe.torsion_combination_smul_eq_zero hz1 hz2 n1 n2 v1 h
  · rw [add_comm]; exact VGe.torsion_combination_smul_eq_zero hz2 hz1 n2 n1 v2 h
end VGe
end Formalism.MainNotions.OrbitPlaces
