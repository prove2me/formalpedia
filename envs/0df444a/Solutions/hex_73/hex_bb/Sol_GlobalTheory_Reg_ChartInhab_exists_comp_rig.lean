-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.exists_comp_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:55:25.98925+00:00
-- url     : https://prove2.me/submissions/85a5d75c-8e25-470d-8c4f-05e41e4a620a

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_42.hex_c5.Thm_GlobalTheory_Reg_ChartInhab_rigIso_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution {S S' S'' : Scheme.{0}} {t : SAB H S} {t' : SAB H S'} {t'' : SAB H S''} {f : S' ⟶ S}
    {g : S'' ⟶ S'} (m : SABMap t' t f) (m' : SABMap t'' t' g) (x : S'' ⟶ S) (hx : x = g ≫ f)
    {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {w' : LB.Iso t''.PP.L (t'.PP.L.pull m'.φ)}
    (hw : RigIso m w) (hw' : RigIso m' w') :
    ∃ n : SABMap t'' t x, n.φ = m'.φ ≫ m.φ ∧ ∃ w'' : LB.Iso t''.PP.L (t.PP.L.pull n.φ), RigIso n w'' ∧
      ∀ (Y : Scheme.{0}) (r : Y ⟶ t''.G.left) (y : Y) (j : t.PP.L.ι) (i : t'.PP.L.ι) (k : t''.PP.L.ι),
        m.φ (m'.φ (r y)) ∈ t.PP.L.U j → m'.φ (r y) ∈ t'.PP.L.U i → r y ∈ t''.PP.L.U k →
        gw w'' r y j k = gw w (r ≫ m'.φ) y j i * gw w' r y i k := by
  subst hx
  let n : CubeMap t''.G t.G :=
    { F := m'.cm.F ≫ m.cm.F, F3 := m'.cm.F3 ≫ m.cm.F3, e := m'.cm.e ≫ m.cm.e
      e_comm := by rw [← Category.assoc, m'.cm.e_comm, Category.assoc, m.cm.e_comm, Category.assoc]
      psum_comm := fun I => by
        rw [← Category.assoc, m'.cm.psum_comm, Category.assoc, m.cm.psum_comm, Category.assoc] }
  have hb : n.e = g ≫ f := by
    show m'.cm.e ≫ m.cm.e = g ≫ f
    rw [m'.base, m.base]
  have ha : ∀ a, (t''.act.act a).left ≫ n.F = n.F ≫ (t.act.act a).left := fun a => by
    show _ ≫ m'.cm.F ≫ m.cm.F = (m'.cm.F ≫ m.cm.F) ≫ _
    rw [← Category.assoc, m'.act, Category.assoc, m.act, Category.assoc]
  let N : SABMap t'' t (g ≫ f) := ⟨n, m'.cart.comp m.cart, hb, ha,
    pullCubComp _ _ _ _ _ _ m.cm m'.cm n _ _ _ _ _ _ rfl rfl rfl m.lin m'.lin⟩
  obtain ⟨g1, r1⟩ := (rigIso_iff m w).1 hw
  obtain ⟨g2, r2⟩ := (rigIso_iff m' w').1 hw'
  obtain ⟨w'', T⟩ := exists_comp t'.PP.isLB w w' g1 g2 t.PP.isLB t''.PP.isLB
  exact ⟨N, rfl, w'', (rigIso_iff N w'').2 ⟨T.pgen_comp t'.PP.isLB g1 g2,
    T.pmaps_comp t'.PP.isLB (fun _ => m'.cm.e_comm) r1 r2⟩, T⟩
end GlobalTheory.Reg.ChartInhab
