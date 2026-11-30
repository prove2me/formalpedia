-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.adjoin_insert_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:23:15.908642+00:00
-- url     : https://prove2.me/submissions/f4987e47-c912-4f35-b6fd-680211e90761

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_cd.hex_50.Thm_P2M_GlobalTheory_Reg_CellChart_adjoin_insert_eq__02925baf2d2c
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {K O A F Ω : Type} [Field K] [CommRing O] [Algebra O K] [CommRing A] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] (i : A →+* F) (g : A →+* Ω)
    (hg : ∀ a, g a = algebraMap F Ω (i a)) (a₀ : A) (gens X : Set Ω)
    (h1 : ∀ a, g a ∈ Subring.closure (Set.range ((algebraMap K Ω).comp (algebraMap O K)) ∪ gens))
    (h2 : X ⊆ gens)
    (h3 : gens ⊆ Algebra.adjoin K (algebraMap F Ω '' (Algebra.adjoin K (insert (i a₀)⁻¹ (Set.range i)) : Set F) ∪ X)) :
    Algebra.adjoin K (insert (g a₀)⁻¹ gens) =
      Algebra.adjoin K (algebraMap F Ω '' (Algebra.adjoin K (insert (i a₀)⁻¹ (Set.range i)) : Set F) ∪ X) := by
  rw [hg]
  exact adjoin_insert_eq' i a₀ gens X (fun a => hg a ▸ h1 a) h2 h3
end GlobalTheory.Reg.CellChart
