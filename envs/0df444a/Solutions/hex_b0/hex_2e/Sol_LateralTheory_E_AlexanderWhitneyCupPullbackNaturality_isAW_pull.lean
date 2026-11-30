-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.isAW_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:06.684963+00:00
-- url     : https://prove2.me/submissions/296aeae6-aefa-4758-890b-47057a85ee85

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_1d.hex_94.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_sub_map
import Theorems.hex_41.hex_c7.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_ev_pcoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
variable (hE : LeafEvPull)
include hE
namespace LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem _root_.solution {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E E' : Spc} (f : E ⟶ E') {n m k : ℤ}
    (hk : n + m = k) {α : Cocycle ((chains R).obj E') I n} {β : Cocycle ((chains R).obj E') J m}
    {γ : Cocycle ((chains R).obj E') K k} (h : μ.IsAW hk α.1 β.1 γ.1) :
    μ.IsAW hk (pcoc f α).1 (pcoc f β).1 (pcoc f γ).1 := by
  intro N w hw U x
  refine (hE R f γ.1 N w hw U x).trans ((h N w hw U (Sx.map f x)).trans (Finset.sum_congr rfl fun p _ => ?_))
  rw [sub_map, sub_map, ev_pcoc hE, ev_pcoc hE]
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
