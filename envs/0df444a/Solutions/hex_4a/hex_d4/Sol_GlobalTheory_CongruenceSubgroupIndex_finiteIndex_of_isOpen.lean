-- Prove2me | solution 1 for GlobalTheory.CongruenceSubgroupIndex.finiteIndex_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:48.758136+00:00
-- url     : https://prove2.me/submissions/8905697f-e029-4b3c-ae3d-6b6cb2645d5f

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
import Theorems.hex_83.hex_13.Thm_GlobalTheory_CongruenceSubgroupIndex_isCompact_units
import Theorems.hex_c1.hex_43.Thm_GlobalTheory_CongruenceSubgroupIndex_valuation_div_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CongruenceSubgroupIndex
theorem _root_.solution {H : Subgroup Kˣ} (hH : IsOpen (H : Set Kˣ)) {x : Kˣ}
    (hx : GlobalTheory.SmGL.ord K x = 1) (hxH : x ∈ H) : H.FiniteIndex := by
  haveI : DiscreteTopology (Kˣ ⧸ H) := QuotientGroup.discreteTopology hH
  have hc := (isCompact_units (K := K)).image (QuotientGroup.continuous_mk (N := H))
  have hu : ((↑) : Kˣ → Kˣ ⧸ H) '' {x : Kˣ | valuation K (x : K) = 1} = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨y / x ^ GlobalTheory.SmGL.ord K y, valuation_div_zpow hx y, ?_⟩
    rw [QuotientGroup.eq]
    have : (y / x ^ GlobalTheory.SmGL.ord K y)⁻¹ * y = x ^ GlobalTheory.SmGL.ord K y := by
      rw [inv_div, div_mul_cancel]
    rw [this]
    exact H.zpow_mem hxH _
  rw [hu] at hc
  haveI : Finite (Kˣ ⧸ H) := Set.finite_univ_iff.1 hc.finite_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient
end GlobalTheory.CongruenceSubgroupIndex
