-- Prove2me | solution 1 for GlobalTheory.FrameLift.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:35.726278+00:00
-- url     : https://prove2.me/submissions/b44b03c4-fd8c-4216-9b0f-83fee3e49ce1

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
namespace GlobalTheory.FrameLift
theorem _root_.solution (hL : L.IsLB) (hL₂ : L₂.IsLB) {w : LB.Iso L₂ (L.pull φ)} (hw : w.IsGen) {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A}
    {p : Y₂ ⟶ Y} (hp : p ≫ q = q₂ ≫ φ) (s : LB.Sec (LOne L q)) : ∃ s₂ : LB.Sec (LOne L₂ q₂), Rel w p s₂ s := by
  have e : ∀ y, q (p y) = φ (q₂ y) := fun y => pt_eq hp y
  have le : ∀ i j, ch L₂ q₂ j ⊓ p ⁻¹ᵁ ch L q i ≤ q₂ ⁻¹ᵁ ((L.pull φ).U (fun _ => i) ⊓ L₂.U j) := fun i j y hy =>
    ⟨mem_pull.2 (e y ▸ mem_ch.1 hy.2), mem_ch.1 hy.1⟩
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) i j, q (p (r z)) ∈ L.U i → q₂ (r z) ∈ L₂.U j →
      gm r z _ (res (le i j) (pullU q₂ _ (w.s (fun _ => i, j))))⁻¹ = (gw w (r ≫ q₂) z i j)⁻¹ := fun Z r z i j hi hj =>
    have hz : r z ∈ ch L₂ q₂ j ⊓ p ⁻¹ᵁ ch L q i := ⟨mem_ch.2 hj, mem_ch.2 hi⟩
    (map_inv _ _).trans (congrArg (·⁻¹) ((gm_res r z _ hz _).trans (gm_pull r q₂ z _ (le i j hz) _)))
  obtain ⟨s₂, hs⟩ := exists_move hL hL₂ p (fun i j => (res (le i j) (pullU q₂ _ (w.s (fun _ => i, j))))⁻¹)
    (fun y i i' j j' hi hi' hj hj' => by
      rw [v _ _ y i j hi hj, v _ _ y i' j' hi' hj', Category.id_comp,
        (isGen_iff w).1 hw _ q₂ y i i' j j' (e y ▸ hi) (e y ▸ hi') hj hj', hp]
      simp only [mul_inv, inv_inv]
      rw [mul_right_comm, mul_right_comm _ _ (gm (q₂ ≫ φ) y _ _), inv_mul_cancel, _root_.one_mul]) s
  refine ⟨s₂, fun Z r z i j hi hj => ?_⟩
  rw [hs Z r z i j (e _ ▸ hi) hj, v Z r z i j (e _ ▸ hi) hj, Units.mul_inv_cancel_left]
end GlobalTheory.FrameLift
