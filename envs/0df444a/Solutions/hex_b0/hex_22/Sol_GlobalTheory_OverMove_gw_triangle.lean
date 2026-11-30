-- Prove2me | solution 1 for GlobalTheory.OverMove.gw_triangle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:12:26.185515+00:00
-- url     : https://prove2.me/submissions/5a6f5496-2be3-40b8-9ed7-afe4282d3882

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Theorems.hex_fb.hex_f2.Thm_GlobalTheory_OverMove_gw_eq_of_pmaps
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_25.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullCubical_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S₂ T : Scheme.{0}}
namespace GlobalTheory.OverMove
theorem _root_.solution {t : SAB H S} {t₂ : SAB H S₂} {u : SAB H T} {r r' : S₂ ⟶ S} {ρ : S₂ ⟶ S₂} {x : T ⟶ S₂}
    (hu : Function.Surjective u.G.hom.appTop.hom)
    (m : SABMap t₂ t r) (m' : SABMap t₂ t r') (ν : SABMap t₂ t₂ ρ) (n : SABMap u t₂ x)
    (hφ : n.φ ≫ m.φ = (n.φ ≫ ν.φ) ≫ m'.φ) (hx : x ≫ r = (x ≫ ρ) ≫ r')
    {w₀ : LB.Iso t₂.PP.L (t.PP.L.pull m.φ)} {w₀' : LB.Iso t₂.PP.L (t.PP.L.pull m'.φ)}
    {w : LB.Iso t₂.PP.L (t₂.PP.L.pull ν.φ)} (h₀ : RigIso m w₀) (h₀' : RigIso m' w₀') (h : RigIso ν w)
    {Z : Scheme.{0}} (f : Z ⟶ u.G.left) (z : Z) (j : t.PP.L.ι) (i' i : t₂.PP.L.ι)
    (hj : m.φ (n.φ (f z)) ∈ t.PP.L.U j) (hi' : ν.φ (n.φ (f z)) ∈ t₂.PP.L.U i') (hi : n.φ (f z) ∈ t₂.PP.L.U i) :
    gw w₀ (f ≫ n.φ) z j i = gw w₀' ((f ≫ n.φ) ≫ ν.φ) z j i' * gw w (f ≫ n.φ) z i' i := by
  obtain ⟨v, gv, rv, -⟩ := (isPullCubical_iff n.cm t₂.cub u.cub).1 n.lin
  obtain ⟨a, Ta⟩ := exists_comp t₂.PP.isLB w₀ v h₀.1 gv t.PP.isLB u.PP.isLB
  obtain ⟨b, Tb⟩ := exists_comp t₂.PP.isLB w v h.1 gv t₂.PP.isLB u.PP.isLB
  have gb := Tb.pgen_comp t₂.PP.isLB h.1 gv
  have rb := Tb.pmaps_comp t₂.PP.isLB (fun _ => n.cm.e_comm) h.2 rv
  obtain ⟨c, Tc⟩ := exists_comp t₂.PP.isLB w₀' b h₀'.1 gb t.PP.isLB u.PP.isLB
  have ga := Ta.pgen_comp t₂.PP.isLB h₀.1 gv
  have ra := Ta.pmaps_comp t₂.PP.isLB (fun _ => n.cm.e_comm) h₀.2 rv
  have gc := Tc.pgen_comp t₂.PP.isLB h₀'.1 gb
  have rc := Tc.pmaps_comp t₂.PP.isLB (fun _ => by
    rw [← Category.assoc, n.cm.e_comm, Category.assoc, ν.cm.e_comm, Category.assoc]) h₀'.2 rb
  obtain ⟨k, hk⟩ := exists_chart u.PP.isLB (f z)
  have e := gw_eq_of_pmaps (S := T) (S₀ := S) t.PP.isLB u.PP.isLB u.G.hom (eSec u.G) (Over.w η[u.G]) hu hφ ga gc
    (h₁ := n.cm.e ≫ m.cm.e) (h₂ := (n.cm.e ≫ ν.cm.e) ≫ m'.cm.e)
    (by rw [n.base, m.base, m'.base, ν.base]; exact hx) ra rc f z j k
  have hj' : m'.φ ((n.φ ≫ ν.φ) (f z)) ∈ t.PP.L.U j := by
    have := congrArg (fun g : u.G.left ⟶ t.G.left => g (f z)) hφ
    exact (show m.φ (n.φ (f z)) = m'.φ ((n.φ ≫ ν.φ) (f z)) from this) ▸ hj
  rw [Ta Z f z j i k hj hi hk, Tc Z f z j i' k hj' hi' hk, Tb Z f z i' i k hi' hi hk, ← _root_.mul_assoc] at e
  rw [Category.assoc]
  exact mul_right_cancel e
end GlobalTheory.OverMove
