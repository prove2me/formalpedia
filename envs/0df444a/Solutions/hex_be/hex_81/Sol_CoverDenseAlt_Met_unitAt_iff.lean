-- Prove2me | solution 1 for CoverDenseAlt.Met.unitAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:46:49.526129+00:00
-- url     : https://prove2.me/submissions/ef03e5bb-6a61-4e9e-bfd9-457db882a397

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_exists
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_mul
import Theorems.hex_5a.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_ne_zero
import Theorems.hex_77.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_spec
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {y : (Σ k, J k) → Ω}
namespace CoverDenseAlt.Met
theorem _root_.solution (hξ : IsCptGen ξ) {z : Sp ℂ ⟶ X} (hz : genPt ξ ⤳ centre z) {a : Ω} {s : ℂ}
    (h : ValAt ξ z a s) : unitAt ξ ⟨centre z, hz⟩ a ↔ s ≠ 0 := by
  constructor
  · rintro ⟨h0, -, h2⟩ hs
    obtain ⟨t, ht⟩ := ArchB.val_exists (R := ℂ) h2
    have h3 := ArchB.val_mul h ht
    rw [mul_inv_cancel₀ h0, hs, zero_mul] at h3
    exact zero_ne_one (CxVal.unique h3 (CxVal.one hz))
  · intro hs
    exact ⟨ArchB.val_ne_zero hξ (r := Units.mk0 s hs) h, (ArchB.val_spec h).2, (ArchB.val_spec (CxVal.inv h hs)).2⟩
end CoverDenseAlt.Met
