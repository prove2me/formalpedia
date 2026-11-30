-- Prove2me | solution 1 for GlobalTheory.TranslMove.exists_normMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:04:20.103456+00:00
-- url     : https://prove2.me/submissions/5d241ef1-8cb1-4778-8c8e-3d77ed51ac6d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_TranslMove_val_move
import Theorems.hex_23.hex_68.Thm_GlobalTheory_TranslMove_exists_genRel
import Theorems.hex_a0.hex_20.Thm_GlobalTheory_TranslMove_pt_pow
import Theorems.hex_96.hex_ef.Thm_GlobalTheory_TranslMove_val_rigPow
import Theorems.hex_95.hex_ee.Thm_GlobalTheory_NormMulUniv_eSec_mulA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left} {L₀ : LB G.left} {L₁ : LB A.left}
  (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {w : LB.Iso L₁ (L₀.pull φ)} (hw : w.IsGen)
  {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
  (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
include hp hL₀ hL₁ hw h₁ h₂
omit h₁ h₂
namespace GlobalTheory.TranslMove
theorem _root_.solution {ρ₀ : LB.Gen (L₀.pull (eSec G))} {ρ : LB.Gen (L₁.pull (eSec A))}
    {e : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S)).left} (he : eSec A ≫ φ = e ≫ eSec G)
    (hρ : PMaps w (K := PUnit) (fun _ => eSec A) (fun _ => eSec G) (fun _ => 1) ρ ρ₀ e) (N : ℕ)
    {α₀ : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![𝟙 G.left, (mulA G N).left] ![(N : ℤ) ^ 2, -1])} (g₀ : α₀.IsGen)
    (n₀ : IsNormMul G L₀ ρ₀ N α₀) :
    ∃ α : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![𝟙 A.left, (mulA A N).left] ![(N : ℤ) ^ 2, -1]), α.IsGen ∧
      IsNormMul A L₁ ρ N α ∧ GenRel w φ α₀ α := by
  obtain ⟨α, hα, hv⟩ := exists_genRel hL₀ hL₁ hw φ (a := 𝟙 A.left) (b := (mulA A N).left)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (pt_pow hp (T := A) (T₀ := G) (x := 𝟙 A) (x₀ := 𝟙 G) ((Category.comp_id _).trans (Category.id_comp _).symm) N) α₀ g₀
  refine ⟨α, hα, corr_of_val hL₁ fun y J hJ => ?_, hv⟩
  obtain ⟨J₀, hJ₀⟩ := exists_good_pt hL₀ y
  have a₁ := hv _ (eSec A) y J₀ J hJ₀ hJ
  have a₂ := val_move (fun _ => he) hρ (𝟙 _) hJ₀ hJ
  have a₃ := (val_pull hJ₀ α₀ (eSec G) e).symm.trans ((val_corr hJ₀ n₀ e).trans ((val_mul hJ₀ _ _ _).trans
    (congrArg₂ (· * ·) (val_rigPow _ _ _ _ _) (val_inv _ _))))
  rw [Category.id_comp, Fintype.prod_unique, Category.id_comp, zpow_one] at a₂
  rw [← he, a₁, a₂, Category.comp_id, NormMulUniv.eSec_mulA] at a₃
  refine (val_pull hJ _ _ _).trans (Eq.trans ?_ ((val_mul hJ _ _ _).trans
    (congrArg₂ (· * ·) (val_rigPow _ _ _ _ _) (val_inv _ _))).symm)
  rw [Category.id_comp]
  rw [mul_zpow, mul_inv, _root_.mul_mul_mul_comm, zpow_neg_one] at a₃
  exact mul_left_cancel a₃
end GlobalTheory.TranslMove
