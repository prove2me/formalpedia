-- Prove2me | solution 1 for GlobalTheory.OverMove.gs_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:19:51.029433+00:00
-- url     : https://prove2.me/submissions/6355d7df-f8ce-4be6-a2bb-18f13df1b833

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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.OverMove
theorem _root_.solution {F : X' ⟶ X} (w : LB.Iso L' (L.pull F)) {p : Y ⟶ X} {p' : Y' ⟶ X'} {pm : Y' ⟶ Y}
    (hpm : pm ≫ p = p' ≫ F)
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => 1)))
    (s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => p') (fun _ => 1)))
    (t : LB.Sec (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => p') (fun _ => 1)))
    (h₁ : SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => p') (fun _ => 1)) s' t)
    (h₂ : ∀ (i : Fin 1 → L.ι)
      (h : (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => p') (fun _ => 1)).U (fun _ _ => i 0) ≤
        pm ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => 1)).U i),
      (pm.appLE _ _ h).hom (s.f i) = t.f (fun _ _ => i 0))
    {Z : Scheme.{0}} (r : Z ⟶ Y') (z : Z) (j : L.ι) (i : L'.ι) (hj : F (p' (r z)) ∈ L.U j) (hi : p' (r z) ∈ L'.U i) :
    gs (r ≫ pm) z _ (s.f (fun _ => j)) = (gw w (r ≫ p') z j i).val * gs r z _ (s'.f (fun _ => i)) := by
  have hle : (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => p') (fun _ => 1)).U (fun _ _ => j) ≤
      pm ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => 1)).U (fun _ => j) := fun y hy =>
    Set.mem_iInter.2 fun _ => by
      have := mem_pull.1 (Set.mem_iInter.1 hy 0)
      show (pm ≫ p) y ∈ L.U j
      rw [hpm]; exact this
  have hm : r z ∈ LB.wchart (L.pull F) (fun _ : Fin 1 => p') (fun _ _ => j) ⊓
      LB.wchart L' (fun _ : Fin 1 => p') (fun _ => i) :=
    ⟨Set.mem_iInter.2 fun _ => mem_pull.2 hj, Set.mem_iInter.2 fun _ => hi⟩
  have e₁ := gs_appLE pm _ _ hle r z hm.1 (s.f (fun _ => j))
  have e₂ := congrArg (gs r z _) (h₁ (fun _ _ => j, fun _ => i))
  rw [← e₁, h₂ (fun _ => j) hle]
  refine (gs_res r z _ hm _).symm.trans (e₂.trans ((gs_mul r z _ hm _ _).trans
    (congrArg₂ (· * ·) ((gs_unit r z _ hm _).trans (congrArg Units.val ?_)) (gs_res r z _ hm _))))
  have key : gm r z (LB.wchart (L.pull F) (fun _ : Fin 1 => p') (fun _ _ => j) ⊓
      LB.wchart L' (fun _ : Fin 1 => p') (fun _ => i))
      ((LB.linCombIso w (K := Fin 1) (fun _ => p') (fun _ => 1)).s (fun _ _ => j, fun _ => i)) =
      ∏ _k : Fin 1, gw w (r ≫ p') z j i ^ (1 : ℤ) := by
    show gm r z _ (∏ _k : Fin 1, (res _ (pullU p' _ (w.s (fun _ => j, i)))) ^ (1 : ℤ)) = _
    rw [Fin.prod_univ_one, Fin.prod_univ_one, zpow_one, zpow_one]
    exact (gm_res r z _ hm _).trans (gm_pull r p' z ((L.pull F).U (fun _ => j) ⊓ L'.U i) ⟨mem_pull.2 hj, hi⟩ _)
  rw [Fin.prod_univ_one, zpow_one] at key
  exact key
end GlobalTheory.OverMove
