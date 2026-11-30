-- Prove2me | solution 1 for GlobalTheory.LocalFibre.exists_polAV_of_sabMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:33:23.013135+00:00
-- url     : https://prove2.me/submissions/f4a8d51f-54ff-402d-b2c4-9c1e824effb6

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_LocalFibre_connectedSpace_sp
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocalFibre
namespace GlobalTheory.LocalFibre
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}}
    {t : SAB H S} (hp : IsProper t.G.hom) (hA : Out.RelAmple t.G t.PP.L) (hK : Out.KTriv t.G t.PP.L)
    {R : Type} [CommRing R] [IsLocalRing R] {y : Sp R ⟶ S} {t' : SAB H (Sp R)} (m : SABMap t' t y) :
    ∃ (P : Out.PolAV (Sp R)) (φ : P.A.left ⟶ t.G.left) (act : OAct (𝓞 E) P.A),
      IsGrpPullback P.A t.G y φ ∧ LBIso P.L (t.PP.L.pull φ) ∧ ∀ a, (act.act a).left ≫ φ = φ ≫ (t.act.act a).left := by
  have := t'.semi.smooth
  have := t'.semi.geomConnected
  obtain ⟨w, g, -⟩ := m.lin
  obtain ⟨U, hU, hc, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤)
    (x := y (IsLocalRing.closedPoint R)) trivial
  have hy : ∀ x, y x ∈ U := fun x =>
    (congrArg (fun V => x ∈ V) (Scheme.preimage_eq_top_of_closedPoint_mem y hc)).mpr trivial
  have am := relAmple_pull m.cart.1 t.PP.isLB t'.PP.isLB ((isGen_iff w).1 g) U hU hy hA
  have kt := kTriv_pull m.cart t.PP.isLB t'.PP.isLB ((isGen_iff w).1 g) hK
  have := connectedSpace_sp R
  have : ConnectedSpace t'.G.left := GeometricallyConnected.connectedSpace t'.G.hom t'.G.hom.isOpenMap
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected t'.G.hom (eSec t'.G (IsLocalRing.closedPoint R))
  obtain ⟨-, ws, gs', -⟩ := t'.sym
  exact ⟨{ A := t'.G, g := d, smoothDim := hd, L := t'.PP.L, isLB := t'.PP.isLB, ample := am, ktriv := kt
           isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 hp, ‹_›⟩
           rigid := ⟨t'.PP.rig, t'.PP.rigGen⟩
           sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ },
    m.φ, t'.act, m.cart, ⟨w, g⟩, m.act⟩
end GlobalTheory.LocalFibre
