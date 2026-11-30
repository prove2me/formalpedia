-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gx_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:30.256897+00:00
-- url     : https://prove2.me/submissions/2dae2413-0445-454a-bb87-41db80df1251

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {g g' g'' : GtPtF D F} (h : g.IsAdd g' g'') (χ : D.X) : gx σ hJ g'' χ = gx σ hJ g χ * gx σ hJ g' χ := by
  refine Ex.ext ((congrArg (σ ≫ ·) h.1).trans (MonObj.comp_mul _ _ _)) (eq_mul_inv_of_mul_eq ?_)
  have e := (val_mul hJ _ _ _).symm.trans ((val_corr hJ (h.2 χ) σ.left).trans (val_mul hJ _ _ _))
  refine Eq.trans (congrArg₂ (· * ·) rfl ?_) e
  exact ((val_cub D.cub σ hJ _ _ _).trans (congrArg (fun c => cubV D.cub y J c _ _) (comp_cP D σ χ))).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
