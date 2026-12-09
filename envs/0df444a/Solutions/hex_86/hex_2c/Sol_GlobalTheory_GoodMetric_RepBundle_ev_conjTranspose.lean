-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RepBundle.ev_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:38:05.031964+00:00
-- url     : https://prove2.me/submissions/66cb5fd6-f3b8-4b5f-9a5f-10755ed1181e

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_PolyNorm_ev_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_59.hex_9e.Thm_ReciprocityTheory_PGsh_BX_ev_map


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
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix ComplexOrder Topology ContDiff
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RepBundle
variable {ι : Type} {m : ι → ℕ}
variable (ρ : PolyRep m)
variable {K : Type} [Field K] {A : Mat m K}
namespace GlobalTheory.GoodMetric.RepBundle
theorem _root_.solution (A : Mat m ℂ) : ρ.ev (fun τ => (A τ)ᴴ) = (ρ.ev A)ᴴ := by
  have e : (fun τ => (A τ)ᴴ) = Mat.map (fun τ => (A τ)ᵀ) (starRingEnd ℂ) := rfl
  rw [e, ev_map]
  show (evEnt ρ.ent fun τ => (A τ)ᵀ).map _ = _
  rw [ρ.transp]
  rfl
end GlobalTheory.GoodMetric.RepBundle
