-- Prove2me | solution 1 for GlobalTheory.Frames.eigenbasis_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:23:02.524145+00:00
-- url     : https://prove2.me/submissions/29baf309-b95e-496a-8cc7-0293ac2bb874

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasisStatement
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChangeStatement
import Definitions.hex_80.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChange
import Theorems.hex_66.hex_fe.Thm_GlobalTheory_Frames_EigenBaseChange_isTanAt_baseChange
import Theorems.hex_5d.hex_b8.Thm_GlobalTheory_Frames_EigenBaseChange_isEigAt_baseChange
import Theorems.hex_71.hex_4d.Thm_GlobalTheory_Frames_eigBasis_iff_tanBasis
import Theorems.hex_2d.hex_e8.Thm_GlobalTheory_Frames_tanBasis_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory.Frames.EigenBaseChange
namespace GlobalTheory.Frames
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S : Type) [CommRing S] [Algebra c.F S] (T : Type) [CommRing T] [Algebra c.F T] (ψ : S →ₐ[c.F] T) (y : FrPt Xo c S) (τ : E →+* ℂ) (w : (Sp (DualNumber T) ⟶ Xo.univ.t.G.left)), IsTanAt (spMap ψ.toRingHom ≫ y.x) w → IsEigAt c τ w → ∃! a : Fin (Dw.mult τ) → T, IsCombAt (spMap ψ.toRingHom ≫ y.x) (fun i => spMap (dualMap ψ.toRingHom) ≫ y.u τ i) a w := by
  intro E _ _ _ H Dw l Xo c S _ _ T _ _ ψ y τ w hw he
  let e := (Fintype.equivFin ((σ : E →+* ℂ) × Fin (Dw.mult σ))).symm
  have hS := (eigBasis_iff_tanBasis E H Dw l Xo c S y.x y.u _ e y.tan y.eig).1 y.basis
  have hT := tanBasis_baseChange E H Dw l Xo S T ψ.toRingHom y.x _ _ hS
  have key := (eigBasis_iff_tanBasis E H Dw l Xo c T (spMap ψ.toRingHom ≫ y.x)
    (fun σ i => spMap (dualMap ψ.toRingHom) ≫ y.u σ i) _ e
    (fun σ i => EigenBaseChange.isTanAt_baseChange ψ.toRingHom (y.tan σ i))
    (fun σ i => EigenBaseChange.isEigAt_baseChange ψ σ (y.eig σ i))).2 hT
  exact key τ w hw he
end GlobalTheory.Frames
