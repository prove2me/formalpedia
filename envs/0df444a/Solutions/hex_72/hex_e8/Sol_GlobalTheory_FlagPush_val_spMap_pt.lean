-- Prove2me | solution 1 for GlobalTheory.FlagPush.val_spMap_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:58:28.663294+00:00
-- url     : https://prove2.me/submissions/ffe8143b-26ce-4564-91b6-da9792522bca

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOfDominantPointAsTriangularMatrix
import Theorems.hex_3d.hex_8a.Thm_GlobalTheory_Adelic_LinSys_val_spMap_comp
import Theorems.hex_33.hex_36.Thm_GlobalTheory_ZH_RatModel_O_genericPoint
import Theorems.hex_4b.hex_34.Thm_GlobalTheory_ZH_RatModel_val_pt
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_ZH_RatModel_val_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush
namespace GlobalTheory.FlagPush
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (M : RatModel F Ω) {K : Type} [Field K]
    (σ : Ω →+* K) (x : Ω) : M.val (spMap σ ≫ M.pt) x = σ x := by
  have hx : x ∈ M.O (genericPoint M.Z) := by rw [RatModel.O_genericPoint]; exact Algebra.mem_top
  have := M.val_spMap_comp σ M.pt (M.pt_specializes _ _) ⟨x, hx⟩
  rw [RatModel.valLoc_eq_val, RatModel.val_pt] at this
  exact this
end GlobalTheory.FlagPush
