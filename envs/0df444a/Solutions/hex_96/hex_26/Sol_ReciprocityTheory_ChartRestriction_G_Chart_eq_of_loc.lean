-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.eq_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:00.432186+00:00
-- url     : https://prove2.me/submissions/6531275a-23bf-472b-9e54-1a2a630cf203

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {S : Type} [CommRing S] {a b : S}
    (h : ∀ (p : Ideal S) [p.IsMaximal], algebraMap S (Localization.AtPrime p) a = algebraMap S _ b) : a = b := by
  have key : ∀ p : Ideal S, p.IsMaximal → ∃ m ∉ p, m * (a - b) = 0 := by
    intro p hp
    have h1 := @h p hp
    rw [← sub_eq_zero, ← map_sub] at h1
    obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp h1
    exact ⟨m, hm, hm'⟩
  let I : Ideal S := LinearMap.ker (LinearMap.mulRight S (a - b))
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨m, hm, hm'⟩ := key p hp
    exact hm (hIp (LinearMap.mem_ker.mpr (by simpa using hm')))
  have h1 : (1 : S) ∈ I := hI ▸ Submodule.mem_top
  have h2 := LinearMap.mem_ker.mp h1
  simpa [sub_eq_zero] using h2
end ReciprocityTheory.ChartRestriction.G.Chart
