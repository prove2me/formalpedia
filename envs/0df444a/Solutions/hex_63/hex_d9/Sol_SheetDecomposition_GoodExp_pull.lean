-- Prove2me | solution 1 for SheetDecomposition.GoodExp.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:44:37.140222+00:00
-- url     : https://prove2.me/submissions/435522d2-3e37-4548-9c01-b1b1aad6a92c

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_15.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Theorems.hex_f6.hex_9d.Thm_SheetDecomposition_fibreLatVec_move
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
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
    {e : (Fin g → ℂ) → (Sp ℂ ⟶ t.G.left)} (G : GoodExp t z₀ R h e) {e' : (Fin g → ℂ) → (Sp ℂ ⟶ t'.G.left)}
    (hol : IsHolTo Set.univ e') (h₁ : ∀ ζ, e' ζ ≫ m.φ = e ζ) (h₂ : ∀ ζ, e' ζ ≫ t'.G.hom = z) : GoodExp t' z R h e' := by
  have hp := m.cart.1
  have he : (fun ζ => e' ζ ≫ m.φ) = e := funext h₁
  have key : ∀ w u, IsDerivAt0 e' w u → IsDerivAt0 e w (u ≫ m.φ) := fun w u hu => he ▸ isDerivAt0_comp hu m.φ
  refine ⟨hol, h₂, ?_, fun w₁ w₂ u a₁ a₂ => G.uniq _ _ _ (key _ _ a₁) (key _ _ a₂), fun u hu h0 => ?_, fun A₀ x v hv => ?_⟩
  · subst hz
    refine hp.hom_ext ?_ ?_
    · rw [h₁, G.zero]
      exact (LiePull.one_left m.cart z).symm
    · rw [h₂, Over.w]
      rfl
  · obtain ⟨w, hw⟩ := G.onto (u ≫ m.φ) (by rw [Category.assoc, hp.w, ← Category.assoc, hu, Category.assoc, hz])
      (by rw [← Category.assoc, h0, h₁])
    obtain ⟨u', hu'⟩ := exists_isDerivAt0 hol w
    have : u' = u := hp.hom_ext (isDerivAt0_unique (key _ _ hu') hw) ((isDerivAt0_vertical _ _ h₂ hu').trans hu.symm)
    exact ⟨w, this ▸ hu'⟩
  · let v₀ : A₀ → (epsAt z₀ ⟶ t.G) := fun a => Over.homMk ((v a).left ≫ m.φ) (by
      rw [Category.assoc, hp.w, ← Category.assoc, Over.w (v a), ← hz]
      exact Category.assoc _ _ _)
    exact (fibreLatVec_move m hz x v v₀ fun _ => rfl).2 (G.lat A₀ x v₀ fun a => key _ _ (hv a))
end GoodExp
end SheetDecomposition
