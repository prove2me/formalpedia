-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.minor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:25:04.673897+00:00
-- url     : https://prove2.me/submissions/95a07948-a6f6-4166-815f-289f29d002a1

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_e3.hex_ab.Thm_GlobalTheory_Reg_CellChart_lowM_zero
import Theorems.hex_32.hex_f3.Thm_GlobalTheory_Reg_CellChart_lowM_diag
import Theorems.hex_96.hex_9f.Thm_GlobalTheory_Reg_CellChart_cellM_apply
import Theorems.hex_3c.hex_c0.Thm_GlobalTheory_Reg_CellChart_cellM_shape
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_Reg_CellChange_lowM_diag
import Theorems.hex_f6.hex_b9.Thm_GlobalTheory_cell_coordinates_exists_unique
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
variable {T S : Type} [CommRing S] {r : T → ℕ}
variable (σ : ∀ τ, Equiv.Perm (Fin (r τ))) (x : (Σ τ : T, {p : Fin (r τ) × Fin (r τ) // p.1 < p.2}) → S)
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (g : ∀ τ, Matrix (Fin (r τ)) (Fin (r τ)) S) :
    (∀ k, IsUnit (minor σ g k)) ↔ ∃ (x : (Σ τ : T, {p : Fin (r τ) × Fin (r τ) // p.1 < p.2}) → S)
      (b : ∀ τ, Matrix (Fin (r τ)) (Fin (r τ)) S), (∀ τ, (b τ).BlockTriangular id ∧ ∀ i, IsUnit (b τ i i)) ∧
      ∀ τ, g τ = cellM σ x τ * b τ := by
  constructor
  · intro h
    choose u b h0 h1 hb hu hg using fun τ => (cell_coordinates_exists_unique S _ _ (σ τ).toEmbedding (g τ)).1.1
      fun k hk => h ⟨τ, ⟨k, Nat.lt_succ_iff.2 hk⟩⟩
    refine ⟨fun v => u v.1 (σ v.1 v.2.1.2) v.2.1.1, b, fun τ => ⟨hb τ, hu τ⟩, fun τ => ?_⟩
    rw [hg τ]
    congr 1
    ext i j
    obtain ⟨i, rfl⟩ := (σ τ).surjective i
    rw [cellM_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [lowM_zero _ _ _ _ hij]; exact h0 τ i j hij
    · rw [lowM_diag]; exact h1 τ i
    · simp [lowM, hij]
  · rintro ⟨x, b, hb, hg⟩ ⟨τ, k⟩
    exact (cell_coordinates_exists_unique S _ _ (σ τ).toEmbedding (g τ)).1.2
      ⟨_, _, (cellM_shape σ x τ).1, (cellM_shape σ x τ).2, (hb τ).1, (hb τ).2, hg τ⟩ k _
end GlobalTheory.Reg.CellChart
