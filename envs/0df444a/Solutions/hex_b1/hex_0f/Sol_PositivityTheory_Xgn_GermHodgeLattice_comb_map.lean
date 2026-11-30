-- Prove2me | solution 1 for PositivityTheory.Xgn.GermHodgeLattice.comb_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:49:44.091155+00:00
-- url     : https://prove2.me/submissions/79c03e76-6fad-40d8-ab62-a576d964c64f

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cb.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GermHodgeLatticeExists
import Theorems.hex_69.hex_82.Thm_PositivityTheory_Xgn_GermHodgeLattice_comp_prod_ofFn
import Theorems.hex_82.hex_0e.Thm_PositivityTheory_Xgn_GermHodgeLattice_pt_sum
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_32.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_dualMap_epsMul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermHodgeLattice
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
variable (t : SAB H X0)
namespace PositivityTheory.Xgn.GermHodgeLattice
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {x : Sp R ⟶ X0} {x' : Sp R' ⟶ X0}
    (hx : Spec.map (CommRingCat.ofHom f) ≫ x = x') {V : Type} [AddCommGroup V] [Module R' V]
    (M : GlobalTheory.CompanionTheory.Ar.LieModel t.G x' V) {m : ℕ} {v : Fin m → (Sp (DualNumber R) ⟶ t.G.left)} {cf : Fin m → R}
    {w : Sp (DualNumber R) ⟶ t.G.left} (h : IsCombAtG t x v cf w) (b : Fin m → V)
    (hb : ∀ l, (M.pt (b l)).left = Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap f)) ≫ v l) :
    (M.pt (∑ l, f (cf l) • b l)).left = Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap f)) ≫ w := by
  obtain ⟨u, hu, hw⟩ := h
  have e : ∀ l, M.pt (f (cf l) • b l) = LieCarrier.epsHom f x x' hx ≫ u l := fun l => by
    refine Over.OverMorphism.ext ?_
    change _ = Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap f)) ≫ (u l).left
    rw [M.smul, hb, hu]
    have : Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (f (cf l)))) ≫
        Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap f)) =
        Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap f)) ≫
          Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (cf l))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        LieCarrier.dualMap_epsMul]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v l) this).trans (Category.assoc _ _ _))
  rw [← pt_sum, ← hw]
  simp only [e]
  exact (congrArg CommaMorphism.left (comp_prod_ofFn (LieCarrier.epsHom f x x' hx) u)).symm
end PositivityTheory.Xgn.GermHodgeLattice
