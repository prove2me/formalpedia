-- Prove2me | solution 1 for SheetDecomposition.GoodExp.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:43.052073+00:00
-- url     : https://prove2.me/submissions/80c9b37d-ef5c-47d6-b491-649b89018ad7

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_15.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Theorems.hex_f6.hex_9d.Thm_SheetDecomposition_fibreLatVec_move
import Theorems.hex_2c.hex_ed.Thm_SheetDecomposition_fst_alg
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_12.hex_3c.Thm_GlobalTheory_VerticalDeriv_exists_isDerivAt0
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_vertical
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FibreMove GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'}
  {f : X' ⟶ X} {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] {R : RiemLat E g Λ}
variable {h : (Fin g → ℂ) → Fin g → ℂ}
namespace SheetDecomposition
namespace GoodExp
theorem _root_.solution (m : SABMap t' t f) {z : Sp ℂ ⟶ X'} {z₀ : Sp ℂ ⟶ X} (hz : z ≫ f = z₀)
    {e' : (Fin g → ℂ) → (Sp ℂ ⟶ t'.G.left)} (G : GoodExp t' z R h e') : GoodExp t z₀ R h fun ζ => e' ζ ≫ m.φ := by
  have hp := m.cart.1
  have key : ∀ w u, IsDerivAt0 (fun ζ => e' ζ ≫ m.φ) w u → ∃ u', IsDerivAt0 e' w u' ∧ u' ≫ m.φ = u ∧
      u' ≫ t'.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ z := fun w u hu => by
    obtain ⟨u', hu'⟩ := exists_isDerivAt0 G.hol w
    exact ⟨u', hu', isDerivAt0_unique (isDerivAt0_comp hu' m.φ) hu, isDerivAt0_vertical _ _ G.vert hu'⟩
  refine ⟨GlobalTheory.HolTorsion.isHolTo_comp G.hol _, fun ζ => ?_, ?_, fun w₁ w₂ u h₁ h₂ => ?_, fun u hu h0 => ?_,
    fun A₀ x v hv => ?_⟩
  · rw [Category.assoc, hp.w, ← Category.assoc, G.vert, hz]
  · subst hz
    rw [G.zero]
    exact LiePull.one_left m.cart z
  · obtain ⟨u₁, a₁, b₁, c₁⟩ := key _ _ h₁
    obtain ⟨u₂, a₂, b₂, c₂⟩ := key _ _ h₂
    have : u₁ = u₂ := hp.hom_ext (b₁.trans b₂.symm) (c₁.trans c₂.symm)
    subst this
    exact G.uniq _ _ _ a₁ a₂
  · have hc : u ≫ t.G.hom = (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ z) ≫ f := by rw [hu, Category.assoc, hz]
    obtain ⟨w, hw⟩ := G.onto (hp.lift u _ hc) (hp.lift_snd _ _ _) (hp.hom_ext
      (by rw [Category.assoc, hp.lift_fst]; exact h0)
      (by rw [Category.assoc, hp.lift_snd, ← Category.assoc, fst_alg, Category.id_comp, G.vert]))
    have := isDerivAt0_comp hw m.φ
    rw [show hp.lift u _ hc ≫ m.φ = u from hp.lift_fst _ _ _] at this
    exact ⟨w, this⟩
  · choose u' a b c using fun a => key _ _ (hv a)
    let v' : A₀ → (epsAt z ⟶ t'.G) := fun a => Over.homMk (u' a) (c a)
    exact (fibreLatVec_move m hz x v' v b).1 (G.lat A₀ x v' a)
end GoodExp
end SheetDecomposition
