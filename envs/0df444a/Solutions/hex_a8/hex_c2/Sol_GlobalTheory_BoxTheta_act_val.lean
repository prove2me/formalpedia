-- Prove2me | solution 1 for GlobalTheory.BoxTheta.act_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:05:56.060778+00:00
-- url     : https://prove2.me/submissions/9005d9ef-3f29-4ec1-8be0-a82bbb52754d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {S : Scheme.{0}}
namespace GlobalTheory.BoxTheta
theorem _root_.solution {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S} (θ : ThetaGrp A L k T)
    (s s' : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => (snd T A).left) (fun _ => k)))
    (h : IsActOf A L k θ s s') {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J} (hJ : Good L z J) :
    sval s' r z J = (val (L := L) (K := Fin 2) (φ := ![(snd T A).left, (translPt A θ.pt).left]) (ε := ![k, -k])
      θ.φ r z J).val * sval s (r ≫ (translT A θ.pt).left) z J := by
  have hm := hJ.mem (K := Fin 2) ![(snd T A).left, (translPt A θ.pt).left] r
  have e := congrArg (gs r z _) (h (fun a => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] a)))
  have l := chart_le_pull A L (translT A θ.pt) (translPt A θ.pt) (lift_snd _ _)
    (fun a => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] a))
  rw [sval_of s (r ≫ (translT A θ.pt).left) z J (fun _ => J (r ≫ (translPt A θ.pt).left)) (fun _ => by
    rw [Category.assoc, ← Over.comp_left, translT, lift_snd])]
  exact (gs_res r z _ hm _).symm.trans (e.trans ((gs_mul r z _ hm _ _).trans (congrArg₂ (· * ·) (gs_unit r z _ hm _)
    ((gs_res r z l hm _).trans (gs_pull r (translT A θ.pt).left z
      (LB.wchart L (fun _ : Fin 1 => (snd T A).left) (fun _ => J (r ≫ (translPt A θ.pt).left))) (l hm) _)))))
end GlobalTheory.BoxTheta
