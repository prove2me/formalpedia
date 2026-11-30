-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.cup_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:47.740986+00:00
-- url     : https://prove2.me/submissions/70526619-bc74-4cc0-8ae7-4c1d3980cdd1

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_c8.hex_6e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_cpull_mk
import Theorems.hex_b0.hex_2e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_isAW_pull
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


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
theorem _root_.solution (hA : LeafCupAW) (hS : LeafCupSpec) {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E E' : Spc}
    (f : E ⟶ E') {n m k : ℤ} (hk : n + m = k) (a : CohomologyClass ((chains R).obj E') I n)
    (b : CohomologyClass ((chains R).obj E') J m) :
    cpull ((chains R).map f) K k (μ.cup E' hk a b) =
      μ.cup E hk (cpull ((chains R).map f) I n a) (cpull ((chains R).map f) J m b) := by
  obtain ⟨α, rfl⟩ := a.mk_surjective
  obtain ⟨β, rfl⟩ := b.mk_surjective
  obtain ⟨γ, hγ⟩ := hA R μ E' hk α β
  have e1 : μ.cup E' hk (CohomologyClass.mk α) (CohomologyClass.mk β) = CohomologyClass.mk γ :=
    pick_spec (hS R μ E' hk) α β γ hγ
  have e2 : μ.cup E hk (CohomologyClass.mk (pcoc f α)) (CohomologyClass.mk (pcoc f β)) = CohomologyClass.mk (pcoc f γ) :=
    pick_spec (hS R μ E hk) _ _ _ (isAW_pull hE μ f hk hγ)
  rw [e1, cpull_mk, cpull_mk, cpull_mk, e2]
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
