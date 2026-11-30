-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.exists_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:37:59.281075+00:00
-- url     : https://prove2.me/submissions/0fed5fdc-e7cf-4f4d-bf3d-1f99bb003c39

import Definitions.hex_20.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGen
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_9e.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phi_fe
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {D F}
variable (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k)
  (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
include hG hw
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hB : D.TauBimult) (s : Fam D F k) : ∃ t : Fam D F k, PhiVal p w s.s t.s := by
  have ex : ∀ β, ∃ t : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε k)), ∀ α, α + p.y = β →
      ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ DegPre.BF D F) (z : T.left) (J), Good D.P.L z J →
        sval t ρ.left z J = sval (s.s α) (ρ ≫ DegPre.trPt D F p.g.b).left z J *
          (uVal D F k α p.g.b ρ z J * val (LB.mulGen D.P.L _ _ _ _ (p.g.s α) w) (ρ ≫ fst _ _).left z J).val := by
    intro β
    obtain ⟨α₀, rfl⟩ : ∃ α₀, α₀ + p.y = β := ⟨β - p.y, sub_add_cancel _ _⟩
    obtain ⟨⟨u, hu, hc⟩, hv⟩ := gen_phi hG p w hw α₀
    obtain ⟨t, ht⟩ := exists_sec D.P.isLB (φ' := DegPre.famφ D F (α₀ + p.y)) (ε' := DegPre.famε k) (fun U _ h => by
        refine Eq.trans (prod_sum₂ (K := Fin 4) (K' := Fin 4 ⊕ Fin 4) (U := U) _
          (c := ∏ i, h ((DegPre.trPt D F p.g.b).left ≫ DegPre.famφ D F α₀ i) ^ DegPre.famε k i) rfl
          (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _
            (c := ∏ i, h (DegPre.famφ D F (α₀ + p.y) i) ^ DegPre.famε k i) rfl (prod_neg _ _ rfl))) ?_
        exact (mul_comm _ _).trans (inv_mul_cancel_right _ _)) (pullMulSec (s.s α₀) (DegPre.trPt D F p.g.b).left u hu)
    refine ⟨t, fun α hα T ρ z J hJ => ?_⟩
    obtain rfl : α = α₀ := add_right_cancel hα
    exact (ht _ _ z J hJ).trans ((sval_pullMulSec _ _ _ _ _ z hJ).trans
      (congrArg₂ (· * ·) rfl (congrArg Units.val (hv u hu hc T ρ z J hJ))))
  choose t ht using ex
  exact ⟨⟨t, phi_fe hG p w hB s t fun α β h => ht β α h⟩, fun α β h => ht β α h⟩
end ReciprocityTheory.ChartRestriction.G.DVR
