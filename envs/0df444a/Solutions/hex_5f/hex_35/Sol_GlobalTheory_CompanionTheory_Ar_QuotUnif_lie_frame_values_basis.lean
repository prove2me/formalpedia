-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.QuotUnif.lie_frame_values_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:22:20.637299+00:00
-- url     : https://prove2.me/submissions/20794094-af01-4eea-80bd-c5469a033521

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_1a.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteGeneratingValues
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_basis_tr
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_chart
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_a1.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_pt_left_inj
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.Ar.QuotUnif
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (z₀ : Sp ℂ ⟶ X), IsCptGen ξ → genPt ξ ⤳ centre z₀ → ∃ (N : ℕ) (s : Fin N → Li), (∀ i, ∃ v : epsAt z₀ ⟶ G, M.ValAt z₀ (s i) v) ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Mz : LieModel G z₀ V) (b : Fin N → V), (∀ i, M.ValAt z₀ (s i) (Mz.pt (b i))) → LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = ⊤ := by
  intro X Ω _ ξ G _ _ _ Li _ _ M z₀ hξ h
  obtain ⟨R, _, x, hx, F, _, _, MR, n, b₀, hp⟩ := LieVB.exists_chart G (centre z₀)
  have hq' : (X.fromSpecStalk (centre z₀)) (IsLocalRing.closedPoint (X.presheaf.stalk (centre z₀))) ∈
      x.opensRange := by
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hp
  obtain ⟨ψ, hψ⟩ := LieVB.exists_lift (A := X.presheaf.stalk (centre z₀)) x (X.fromSpecStalk (centre z₀)) hq'
  obtain ⟨EA, _, _, ⟨MA⟩⟩ := lieModel_exists X G (X.presheaf.stalk (centre z₀)) (X.fromSpecStalk (centre z₀))
  obtain ⟨-, BA, -, -⟩ := LieVB.basis_tr (A := X.presheaf.stalk (centre z₀)) ψ x (X.fromSpecStalk (centre z₀))
    hψ MR MA b₀
  obtain ⟨i, hi⟩ := LieVB.exists_tr (A := X.presheaf.stalk (centre z₀)) (X.fromSpecStalk (centre z₀)) ξ
    (genMap ξ ⟨centre z₀, h⟩) (LieTangent.spec_genMap ξ ⟨centre z₀, h⟩) MA M
  have hext : ∀ a, M.Extends ⟨centre z₀, h⟩ (i a) (MA.pt a) := fun a => ⟨MA.tan a, hi a⟩
  refine ⟨n, fun k => i (BA k), fun k => ?_, fun V _ _ Mz b hb => ?_⟩
  · obtain ⟨E₀, _, _, ⟨M₀⟩⟩ := lieModel_exists X G ℂ z₀
    obtain ⟨j, hj⟩ := LieVB.exists_tr (A := X.presheaf.stalk (centre z₀)) (X.fromSpecStalk (centre z₀)) z₀
      (Scheme.stalkClosedPointTo z₀).hom (LieTangent.spec_centre z₀) MA M₀
    exact ⟨M₀.pt (j (BA k)), h, _, hext _, hj _⟩
  · obtain ⟨β, B, hB, hβ⟩ := LieVB.basis_tr (R := X.presheaf.stalk (centre z₀))
      (Scheme.stalkClosedPointTo z₀).hom (X.fromSpecStalk (centre z₀)) z₀ (LieTangent.spec_centre z₀) MA Mz BA
    have hbB : b = B := by
      funext k
      obtain ⟨_, v, hv, hw⟩ := hb k
      have hva : MA.pt (BA k) = v := (hext (BA k)).unique (hξ.inj _) hv
      subst hva
      rw [hB]
      exact LieVB.pt_left_inj Mz (hw.trans (hβ _).symm)
    rw [hbB]
    exact ⟨B.linearIndependent, B.span_eq⟩
end GlobalTheory.CompanionTheory.Ar.QuotUnif
