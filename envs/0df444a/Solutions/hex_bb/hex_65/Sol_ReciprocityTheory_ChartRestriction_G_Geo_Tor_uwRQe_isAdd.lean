-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:09:51.335216+00:00
-- url     : https://prove2.me/submissions/441374ef-0220-4590-8d22-9aef7197b195

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Theorems.hex_22.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {g g' g'' : Out.GtPtF D F} (h : g.IsAdd g' g'') :
    (uwRQe_ext D f hf g).IsAdd (uwRQe_ext D f hf g') (uwRQe_ext D f hf g'') := by
  unfold Out.GtPtF.IsAdd at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun χ => corr_of_val D.P.isLB fun p J hJ => ?_⟩
  · show uwRQe_rho f hf ≫ g''.b = padd D.P.A (uwRQe_rho f hf ≫ g.b) (uwRQe_rho f hf ≫ g'.b)
    rw [h1, uwRQe_padd D f hf]
  · refine (val_mul hJ _ _ _).trans ?_
    refine Eq.trans ?_ (val_mul hJ _ _ _).symm
    rw [uwRQe_val D f hf g'' χ _ p J hJ, uwRQe_val D f hf g χ _ p J hJ, uwRQe_val D f hf g' χ _ p J hJ]
    refine (congrArg₂ (· * ·) rfl
      (uwRQe_cub D f hf hJ _ _ _ _ _ _ (uwRQe_cF D f hf χ) rfl rfl (𝟙 _))).trans ?_
    exact (val_mul hJ _ _ _).symm.trans ((val_corr hJ (h2 χ) _).trans (val_mul hJ _ _ _))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
