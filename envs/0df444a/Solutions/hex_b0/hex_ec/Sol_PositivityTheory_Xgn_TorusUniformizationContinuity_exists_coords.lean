-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationContinuity.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:33.201387+00:00
-- url     : https://prove2.me/submissions/31dd0393-1e46-4a48-b502-796c8c4864c7

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_a3.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_one
import Theorems.hex_99.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_unique
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_coords_of_values
import Theorems.hex_b1.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_genMap_germ
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_point_of_ringHom
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_val_prod
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique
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
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
namespace PositivityTheory.Xgn.TorusUniformizationContinuity
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
    [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} {ξ : Sp Ω ⟶ X} (hall : ∀ q : X, genPt ξ ⤳ q)
    (tie : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (p : X) :
    ∃ (W : X.Opens) (hW : IsAffineOpen W), p ∈ W ∧ ∃ t : (Σ k, J k) → Γ(X, W), ∀ (g : Γ(X, W) →+* ℂ)
      (z : Sp ℂ ⟶ X), spMap g ≫ (hW.fromSpec : Sp Γ(X, W) ⟶ X) = z → CoordsAt ξ y z fun q => g (t q) := by
  classical
  obtain ⟨c, hc0, hc⟩ := tie.cover ⟨p, hall p⟩
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (Finset.prod_ne_zero_iff.1 hc0) k (Finset.mem_univ k)
  have hreg : ∀ q : Σ k, J k, ∃ (U : X.Opens) (hp : p ∈ U) (t : Γ(X, U)),
      genMap ξ ⟨p, hall p⟩ (X.presheaf.germ U p hp t) = y q / y ⟨q.1, c q.1⟩ := by
    rintro ⟨k, i⟩
    have h := hc (Function.update c k i)
    simp only at h
    rw [← Finset.prod_div_distrib] at h
    have e1 : ∏ k', y ⟨k', Function.update c k i k'⟩ / y ⟨k', c k'⟩ = y ⟨k, i⟩ / y ⟨k, c k⟩ := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        rw [Function.update_of_ne hb, div_self (hy b)]
      · simp
    rw [e1] at h
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨U, hp, t, ht⟩ := X.presheaf.germ_exist (x := p) σ
    exact ⟨U, hp, t, by rw [ht]; exact hσ⟩
  choose U hp t ht using hreg
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := p) (u := ⋂ q, (U q : Set X)) (Set.mem_iInter.2 hp) (isOpen_iInter_of_finite fun q => (U q).2)
  replace hW : IsAffineOpen W := hW
  have hle : ∀ q, W ≤ U q := fun q a ha => Set.mem_iInter.1 (hWU ha) q
  refine ⟨W, hW, hpW, fun q => X.presheaf.map (homOfLE (hle q)).op (t q), fun g z hz => ?_⟩
  subst hz
  obtain ⟨hcz, hg⟩ := point_of_ringHom hW g
  have V : ∀ q : Σ k, J k, ValAt ξ (spMap g ≫ (hW.fromSpec : Sp Γ(X, W) ⟶ X)) (y q / y ⟨q.1, c q.1⟩)
      (g (X.presheaf.map (homOfLE (hle q)).op (t q))) := by
    intro q
    refine ⟨hall _, X.presheaf.germ W _ hcz (X.presheaf.map (homOfLE (hle q)).op (t q)), ?_, hg _⟩
    rw [genMap_germ W (hall _) hcz, ← genMap_germ W (hall p) hpW, TopCat.Presheaf.germ_res_apply]
    exact ht q
  have h1 : ∀ k, g (X.presheaf.map (homOfLE (hle ⟨k, c k⟩)).op (t ⟨k, c k⟩)) = 1 := by
    intro k
    have := V ⟨k, c k⟩
    rw [div_self (hy k)] at this
    exact val_unique tie.gen this (val_one (hall _))
  refine coords_of_values tie.gen c (fun k => ?_) hy fun c' => ?_
  · simp only [h1]
    exact one_ne_zero
  · rw [← Finset.prod_div_distrib]
    refine val_prod (hall _) _ _ _ fun k _ => ?_
    simp only [h1, div_one]
    exact V ⟨k, c' k⟩
end PositivityTheory.Xgn.TorusUniformizationContinuity
