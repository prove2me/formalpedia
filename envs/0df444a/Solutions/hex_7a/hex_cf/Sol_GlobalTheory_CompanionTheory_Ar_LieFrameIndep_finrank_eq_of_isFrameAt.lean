-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFrameIndep.finrank_eq_of_isFrameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:45:34.885023+00:00
-- url     : https://prove2.me/submissions/a43a3073-d8e5-44da-ac39-03afd2b99e18

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_basis_tr
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_chart
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_56.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_isVB_of_smooth
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFrameIndep
open GlobalTheory.CompanionTheory.Ar.LieVB
namespace GlobalTheory.CompanionTheory.Ar.LieFrameIndep
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {Ω : Type}
    [Field Ω] {ξ : Sp Ω ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) {C : Type} [Field C]
    {z : Sp C ⟶ X} (h : genPt ξ ⤳ centre z) {EC : Type} [AddCommGroup EC] [Module C EC] (N : LieModel G z EC)
    {g : ℕ} (b : Fin g → E) (hξ : IsCptGen ξ) (hb : M.lat.IsFrameAt b ⟨centre z, h⟩) :
    Module.finrank C EC = g := by
  obtain ⟨R, _, x, hx, F, _, _, MR, n', b', hp⟩ := exists_chart G (centre z)
  have hgen : genPt ξ ∈ x.opensRange := h.mem_open x.opensRange.isOpen hp
  obtain ⟨φ, hφ⟩ := exists_lift x ξ hgen
  obtain ⟨a, ha⟩ := exists_lift x z hp
  obtain ⟨_, B, -, -⟩ := basis_tr φ x ξ hφ MR M b'
  obtain ⟨_, BC, -, -⟩ := basis_tr a x z ha MR N b'
  have hC : Module.finrank C EC = n' := by
    rw [Module.finrank_eq_card_basis BC, Fintype.card_fin]
  have hΩ : Module.finrank Ω E = n' := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  haveI : Module.Finite Ω E := Module.Finite.of_basis B
  obtain ⟨U, hU, b₂, hsp, hfr⟩ := (lieLat_isVB_of_smooth X Ω ξ G E M hξ inferInstance).1 ⟨centre z, h⟩ (Set.mem_univ _)
  have h₂ := (hfr ⟨centre z, h⟩ (Set.mem_univ _) hU).2
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range b) := by
    rw [← hsp]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have hk : b₂ k ∈ Submodule.span (regAt ξ ⟨centre z, h⟩) (Set.range b) := by
      rw [← hb.2, h₂]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact (Submodule.span_le_restrictScalars (regAt ξ ⟨centre z, h⟩) Ω (Set.range b)) hk
  have hg : Module.finrank Ω E = g := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hb.1 hspan), Fintype.card_fin]
  rw [hC, ← hΩ, hg]
end GlobalTheory.CompanionTheory.Ar.LieFrameIndep
