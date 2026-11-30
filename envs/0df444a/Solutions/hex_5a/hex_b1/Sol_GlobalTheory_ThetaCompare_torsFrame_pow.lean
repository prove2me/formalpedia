-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.torsFrame_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:27:17.186152+00:00
-- url     : https://prove2.me/submissions/378839dd-bead-4acb-950b-8903c0a2dbb5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_96.hex_b9.Thm_GlobalTheory_ThetaCompare_pt_snd
import Theorems.hex_40.hex_2d.Thm_GlobalTheory_ThetaCompare_val_rigT
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c9.hex_d0.Thm_P2M_GlobalTheory_SymLiftOdd_comp_pow__fae19791c0f2
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
namespace GlobalTheory.ThetaCompare
theorem _root_.solution (hG : GlobalFnsSt) (P : PolAV S) {T : Over S} {m : ℕ}
    {α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(snd T P.A).left, (snd T P.A ^ m).left] ![(m : ℤ) ^ 2, -1])}
    (hα : α.IsGen) {rig : LB.Gen (P.L.pull (eSec P.A))} {x : T ⟶ P.A} {τ} (H : IsTorsFrame P rig m x τ)
    {y : T.left} {J} (hJ : Good P.L y J) :
    val τ (𝟙 _) y J ^ (m ^ 2) * val α (ptSecT P.A 1).left y J =
      val α (ptSecT P.A x).left y J * val rig T.hom y J ^ (m ^ 2) := by
  obtain ⟨-, -, β, hβ, hn, hc⟩ := H
  have rα := Reg.two (y := y) (J := J) α hα (snd T P.A) (snd T P.A ^ m) rfl rfl
  have rβ := Reg.two (y := y) (J := J) (LB.pullGen P.L _ _ β (snd T P.A).left) (DVR.pullGen_isGen _ _ _ _ hβ _)
    (snd T P.A) (snd T P.A ^ m) (Category.comp_id _) (by
      show (snd T P.A ≫ 𝟙 P.A ^ m).left = _
      rw [SymLiftOdd.comp_pow', Category.comp_id])
  have c := (rβ.mul hJ rα.inv).const hG P.isAb P.isLB hJ (fun U _ h => mul_inv_cancel _) x 1
  simp only [val_pull hJ, ← Over.comp_left, pt_snd] at c
  have q₁ := val_corr hJ hn T.hom
  have q₂ := val_corr hJ hc (𝟙 _)
  rw [val_pull hJ, val_mul hJ, val_inv] at q₁
  rw [val_mul hJ, val_pull hJ, val_rigT _ _ hJ, Category.id_comp] at q₂
  have p₁ : val (rigPow P.A P.L rig ((m : ℤ) ^ 2)) T.hom y J = val rig T.hom y J ^ ((m : ℤ) ^ 2) := map_zpow _ _ _
  have p₂ : val (powFrame P.A P.L x τ ((m : ℤ) ^ 2)) (𝟙 _) y J = val τ (𝟙 _) y J ^ ((m : ℤ) ^ 2) := map_zpow _ _ _
  have q₃ : val β (1 : T ⟶ P.A).left y J = _ := q₁.trans (congrArg (· * _) p₁)
  rw [p₂] at q₂
  apply Additive.ofMul.injective
  replace c := congrArg Additive.ofMul c
  replace q₂ := congrArg Additive.ofMul q₂
  replace q₃ := congrArg Additive.ofMul q₃
  simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_zpow] at c q₂ q₃ ⊢
  linear_combination (norm := module) c + q₂ + q₃
end GlobalTheory.ThetaCompare
