-- Prove2me | solution 1 for CoverDenseAlt.Met.frame_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:58.194477+00:00
-- url     : https://prove2.me/submissions/6dc79042-4811-41b1-8f95-d709d77d40a1

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Theorems.hex_d9.hex_53.Thm_CoverDenseAlt_Met_lat_val
import Theorems.hex_7a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_LieFrameIndep_finrank_eq_of_isFrameAt
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_exists
import Theorems.hex_ac.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_coords_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {r : ℕ}
namespace CoverDenseAlt.Met
theorem _root_.solution [IsCommMonObj G] [Smooth G.hom] (hξ : IsCptGen ξ) (M : LieModel G ξ Li)
    (B : Module.Basis (Fin r) Ω Li) (z : Sp ℂ ⟶ X) (h : genPt ξ ⤳ centre z)
    (hB : M.lat.IsFrameAt B ⟨centre z, h⟩) {V : Type} [AddCommGroup V] [Module ℂ V] (Mz : LieModel G z V) :
    ∃ β : Module.Basis (Fin r) ℂ V, (∀ i u, M.ValAt z (B i) (Mz.pt u) ↔ u = β i) ∧
      ∀ e u, M.ValAt z e (Mz.pt u) → ∀ i, ValAt ξ z (B.repr e i) (β.repr u i) := by
  obtain ⟨ev, hev, hsm, hsp⟩ := lat_val X G Ω ξ Li M ℂ z h V Mz hξ inferInstance
  have hmem : ∀ i, B i ∈ M.lat ⟨centre z, h⟩ := fun i => by
    rw [hB.2]; exact Submodule.subset_span ⟨i, rfl⟩
  let b : Fin r → V := fun i => ev ⟨B i, hmem i⟩
  have key : ∀ e (he : e ∈ M.lat ⟨centre z, h⟩), ∃ c : Fin r → ℂ, (∀ i, ValAt ξ z (B.repr e i) (c i)) ∧
      ev ⟨e, he⟩ = ∑ i, c i • b i := by
    intro e he
    have hreg : ∀ i, B.repr e i ∈ regAt ξ ⟨centre z, h⟩ := fun i =>
      TieFrame.coords_mem (a := fun i => B.repr e i) hB.1 (by rw [B.sum_repr, ← hB.2]; exact he) i
    choose c hc using fun i => ArchB.val_exists (R := ℂ) (hreg i)
    refine ⟨c, hc, ?_⟩
    have e1 : (⟨e, he⟩ : M.lat ⟨centre z, h⟩) =
        ∑ i, (⟨B.repr e i, hreg i⟩ : regAt ξ ⟨centre z, h⟩) • (⟨B i, hmem i⟩ : M.lat ⟨centre z, h⟩) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact (B.sum_repr e).symm
    rw [e1, map_sum]
    exact Finset.sum_congr rfl fun i _ => hsm _ _ _ (hc i)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨⟨e, he⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := key e he
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Fintype.card (Fin r) = Module.finrank ℂ V := by
    rw [Fintype.card_fin, LieFrameIndep.finrank_eq_of_isFrameAt M h Mz B hξ hB]
  let β := basisOfTopLeSpanOfCardEqFinrank b hspan hfin
  have hβ : ∀ i, β i = b i := fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank b hspan hfin) i
  refine ⟨β, fun i u => ?_, fun e u hu i => ?_⟩
  · rw [hev, hβ]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hmem i, h.symm⟩⟩
  · obtain ⟨he, rfl⟩ := (hev e u).1 hu
    obtain ⟨c, hc, hc'⟩ := key e he
    have : β.repr (ev ⟨e, he⟩) i = c i := by
      rw [hc']
      simp only [← hβ]
      exact congrFun (β.repr_sum_self c) i
    rw [this]
    exact hc i
end CoverDenseAlt.Met
