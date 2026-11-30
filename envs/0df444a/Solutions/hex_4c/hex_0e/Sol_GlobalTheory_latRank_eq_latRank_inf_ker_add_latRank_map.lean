-- Prove2me | solution 1 for GlobalTheory.latRank_eq_latRank_inf_ker_add_latRank_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:07:43.085318+00:00
-- url     : https://prove2.me/submissions/68efd51e-715f-4060-af67-fb99c91997aa

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
import Theorems.hex_a1.hex_73.Thm_GlobalTheory_LatRankAdd_span_inf_ker
import Theorems.hex_05.hex_63.Thm_GlobalTheory_LatRankAdd_span_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory.LatRankAdd
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (q : (Fin m → K) →ₗ[K] (Fin m' → K))
      (W : Submodule (𝓞 K) (Fin m → K)),
      latRank K W = latRank K (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K))
        + latRank K (W.map (q.restrictScalars (𝓞 K))) := by
  intro K _ _ m m' q W
  unfold latRank
  rw [span_inf_ker q W, span_map q W]
  set S := Submodule.span K (W : Set (Fin m → K))
  rw [add_comm, ← (q.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
end GlobalTheory
