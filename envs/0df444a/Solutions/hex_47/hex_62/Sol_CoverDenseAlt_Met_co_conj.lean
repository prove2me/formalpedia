-- Prove2me | solution 1 for CoverDenseAlt.Met.co_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:27:43.080694+00:00
-- url     : https://prove2.me/submissions/d25536ab-8df9-449b-a1a2-4cf7156c925b

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Theorems.hex_58.hex_a1.Thm_CoverDenseAlt_Met_dual_comp
import Theorems.hex_8f.hex_74.Thm_CoverDenseAlt_Met_co_map
import Theorems.hex_80.hex_5d.Thm_CoverDenseAlt_Met_co_unique
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
    (B : Module.Basis (Fin r) Ω Li) (z : Sp ℂ ⟶ X) (h : genPt ξ ⤳ centre (spMap (starRingEnd ℂ) ≫ z))
    (hB : M.lat.IsFrameAt B ⟨_, h⟩) (v : epsAt z ⟶ G) (v' : epsAt (spMap (starRingEnd ℂ) ≫ z) ⟶ G)
    (hv' : v'.left = spMap (dualMap (starRingEnd ℂ)) ≫ v.left) (i : Fin r) :
    co M B _ v' i = starRingEnd ℂ (co M B z v i) := by
  by_cases hc : ∃ c, Co M B z v c
  · have h1 := co_map (starRingEnd ℂ) M B rfl v v' hv' hc.choose_spec
    have hc' : ∃ c, Co M B _ v' c := ⟨_, h1⟩
    rw [co, co, dif_pos hc, dif_pos hc', co_unique hξ M B _ h hB hc'.choose_spec h1]
  · have hcc : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := RingHom.ext fun a => Complex.conj_conj a
    have hz : spMap (starRingEnd ℂ) ≫ spMap (starRingEnd ℂ) ≫ z = z := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcc, CommRingCat.ofHom_id, Spec.map_id,
        Category.id_comp]
    have hd : dualMap (RingHom.id ℂ) = RingHom.id _ :=
      RingHom.ext fun a => TrivSqZeroExt.ext (by simp [dualMap]) (by simp [dualMap])
    have hv : v.left = spMap (dualMap (starRingEnd ℂ)) ≫ v'.left := by
      rw [hv', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← dual_comp, hcc, hd,
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    have hc' : ¬ ∃ c, Co M B _ v' c := fun ⟨c, h⟩ => hc ⟨_, co_map (starRingEnd ℂ) M B hz v' v hv h⟩
    rw [co, co, dif_neg hc, dif_neg hc']
    simp
end CoverDenseAlt.Met
