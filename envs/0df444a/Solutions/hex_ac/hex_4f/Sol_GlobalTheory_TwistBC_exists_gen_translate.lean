-- Prove2me | solution 1 for GlobalTheory.TwistBC.exists_gen_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:22:35.158843+00:00
-- url     : https://prove2.me/submissions/d152fa9b-feba-4249-9f3d-a9c6a606f9fc

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_a3.hex_6d.Thm_GlobalTheory_TwistBC_trEnd_snd
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
open GlobalTheory GlobalTheory.TwistBC
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (k : ℕ) (α : D.X)
namespace GlobalTheory.TwistBC
theorem _root_.solution {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    {d : Over.mk t ⟶ D.P.A}
    (w : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(snd (Over.mk t) D.P.A).left,
      (translPt D.P.A (toUnit _ ≫ D.c α : Over.mk t ⟶ D.P.A)).left, (translPt D.P.A d).left]
      ![(k : ℤ) - 1, 1, -(k : ℤ)])) (hw : w.IsGen) :
    ∃ u : LB.Gen (LB.LinComb D.P.L (Sum.elim (fun i => (snd (Over.mk t) D.P.A).left ≫ D.famφB α i)
      fun _ : Fin 1 => (trEnd d).left ≫ (snd (Over.mk t) D.P.A).left)
      (Sum.elim (DegPre.famε k) fun _ => -(k : ℤ))), u.IsGen := by
  obtain ⟨e, he⟩ := DVR.exists_gen_of_local (V := K) D.P.L D.P.isLB (K := Fin 2)
    ![(toUnit _ ≫ D.c α : Over.mk t ⟶ D.P.A).left, (toUnit _ ≫ η[D.P.A] : Over.mk t ⟶ D.P.A).left] ![-1, 1]
  have hm := DVR.mulGen_isGen _ _ _ _ _ _ _ hw (DVR.pullGen_isGen _ _ _ _ he (fst (Over.mk t) D.P.A).left)
  have c₁ : ∀ x : 𝟙_ _ ⟶ D.P.A, fst (Over.mk t) D.P.A ≫ toUnit _ ≫ x = snd (Over.mk t) D.P.A ≫ toUnit _ ≫ x :=
    fun x => by rw [comp_toUnit_assoc, comp_toUnit_assoc]
  have c₂ : ∀ x : 𝟙_ _ ⟶ D.P.A, (fst (Over.mk t) D.P.A).left ≫ (toUnit _ ≫ x).left =
      (snd (Over.mk t) D.P.A).left ≫ (toUnit _ ≫ x).left := fun x => congrArg (·.left) (c₁ x)
  have c₃ : (translPt D.P.A (toUnit _ ≫ D.c α : Over.mk t ⟶ D.P.A)).left =
      (snd (Over.mk t) D.P.A).left ≫ (padd D.P.A (𝟙 D.P.A) (toUnit _ ≫ D.c α)).left := by
    rw [← Over.comp_left]
    congr 1
    change (fst _ _ ≫ toUnit _ ≫ D.c α) * snd _ _ = snd _ _ ≫ (𝟙 D.P.A * (toUnit _ ≫ D.c α))
    rw [MonObj.comp_mul, Category.comp_id, c₁, mul_comm]
  obtain ⟨u, hu, -⟩ := exists_gen (φ' := Sum.elim (fun i => (snd (Over.mk t) D.P.A).left ≫ D.famφB α i)
      fun _ : Fin 1 => (trEnd d).left ≫ (snd (Over.mk t) D.P.A).left)
    (ε' := Sum.elim (DegPre.famε k) fun _ => -(k : ℤ)) D.P.isLB (fun U _ h => by
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_three, Fin.prod_univ_two,
        Fin.prod_univ_four, Fin.prod_univ_one, DegPre.famφB, DegPre.famε, trEnd_snd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Category.comp_id, c₃]
      erw [c₂, c₂]
      ac_rfl) _ hm
  exact ⟨u, hu⟩
end GlobalTheory.TwistBC
