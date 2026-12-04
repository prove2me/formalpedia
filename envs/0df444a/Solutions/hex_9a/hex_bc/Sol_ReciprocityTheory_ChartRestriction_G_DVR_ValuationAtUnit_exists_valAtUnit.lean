-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.exists_valAtUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:55:46.83148+00:00
-- url     : https://prove2.me/submissions/d582e28e-27a2-4742-9cb0-cd868c36f37d

import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4e.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationAtUnit
import Theorems.hex_08.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ValuationAtUnit_exists_glue_ratio
import Theorems.hex_fe.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_cover
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
theorem _root_.solution {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))}
    (P : Geo.Tor.PELUnif (maximalIdeal V) t) (k : ℕ) (s : P.U.SecK k) :
    ∃ x, ValAtUnit P k s x := by
  have hL : P.U.LG.L.IsLB := P.U.LG.isLB
  obtain ⟨τ, gτ, vτ⟩ := exists_gen hL (φ' := fun _ : Fin 1 => unitK ≫ gK) (ε' := fun _ => (k : ℤ))
    (fun U _ h => by
      have hu : (unitK : _ ⟶ pullback t.G.hom (jK V)) ≫ gK = jK V ≫ eSec t.G := pullback.lift_fst _ _ _
      rw [Fintype.prod_unique, Fin.prod_univ_one, hu, _root_.mul_one])
    (LB.pullGen P.U.LG.L _ _ (GeneratorPullback.powGen P.U.LG.L _ _ P.U.LG.rig k) (jK V))
    (pullGen_isGen _ _ _ _ (powGen_isGen _ _ _ _ P.U.LG.rigGen k) _)
  have cτ := corr_of_val hL fun y J hJ => vτ _ (𝟙 _) y J hJ
  obtain ⟨a, ha⟩ := exists_glue_ratio (linComb_cover _ hL _ _)
    (pullSec P.U.LG.L (fun _ : Fin 1 => gK) (fun _ => (k : ℤ)) s unitK) τ gτ
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (FractionRing V))).inv).2 a
  refine ⟨x, τ, gτ, cτ, fun j => ?_⟩
  have e := ha j
  rw [← hx] at e
  exact e
end ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
