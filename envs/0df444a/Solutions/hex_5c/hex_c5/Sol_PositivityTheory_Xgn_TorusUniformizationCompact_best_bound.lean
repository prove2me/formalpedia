-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.best_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:13.374311+00:00
-- url     : https://prove2.me/submissions/5f7d8e86-0253-4d54-93c5-707a44012537

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_f5.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_add
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_mul
import Theorems.hex_69.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_val_int
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {κ : Type} {x : κ → Ω}
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution (hall : ∀ q : X, genPt ξ ⤳ q) (c : κ) (a : Ω)
    (ha : a ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c)) :
    ∃ C : ℝ, ∀ z, Best ξ x c z → ∃ r : ℂ, ValAt ξ z a r ∧ ‖r‖ ≤ C := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    exact ⟨1, fun z hz => hz.2 j⟩
  | algebraMap n => exact ⟨‖(n : ℂ)‖, fun z _ => ⟨n, by simpa using ArchC.val_int (hall _) n, le_rfl⟩⟩
  | add a b _ _ iha ihb =>
    obtain ⟨A, hA⟩ := iha
    obtain ⟨B, hB⟩ := ihb
    refine ⟨A + B, fun z hz => ?_⟩
    obtain ⟨r, hr, hr'⟩ := hA z hz
    obtain ⟨s, hs, hs'⟩ := hB z hz
    exact ⟨r + s, ArchB.val_add hr hs, (norm_add_le _ _).trans (add_le_add hr' hs')⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨A, hA⟩ := iha
    obtain ⟨B, hB⟩ := ihb
    refine ⟨A * B, fun z hz => ?_⟩
    obtain ⟨r, hr, hr'⟩ := hA z hz
    obtain ⟨s, hs, hs'⟩ := hB z hz
    refine ⟨r * s, ArchB.val_mul hr hs, ?_⟩
    rw [norm_mul]
    exact mul_le_mul hr' hs' (norm_nonneg _) ((norm_nonneg _).trans hr')
end PositivityTheory.Xgn.TorusUniformizationCompact
