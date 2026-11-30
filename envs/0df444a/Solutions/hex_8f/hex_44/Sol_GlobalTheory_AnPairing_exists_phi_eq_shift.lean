-- Prove2me | solution 1 for GlobalTheory.AnPairing.exists_phi_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:10.508385+00:00
-- url     : https://prove2.me/submissions/a4b3a460-1049-4f38-8450-f01f3bd5947f

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AnPairing_frAt_ne_zero
import Theorems.hex_42.hex_13.Thm_GlobalTheory_AnPairing_fr_period
import Theorems.hex_20.hex_df.Thm_GlobalTheory_AnPairing_th_ex
import Theorems.hex_b6.hex_77.Thm_GlobalTheory_AnPairing_cubN_ex
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_AnPairing_ptB_fst
import Theorems.hex_d9.hex_e2.Thm_GlobalTheory_AnPairing_ptB_prB
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_AnPairing_cPoint_eX
import Theorems.hex_8a.hex_e3.Thm_GlobalTheory_AnPairing_base_b
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_AnPairing_ptB_trPt
import Theorems.hex_ac.hex_8f.Thm_GlobalTheory_AnPairing_sval_fam
import Theorems.hex_6b.hex_f9.Thm_GlobalTheory_AnPairing_val_coord
import Theorems.hex_75.hex_8e.Thm_GlobalTheory_AnPairing_exists_val_line
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_AnArc_ah_add
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AnArc_ah_ne_zero
import Theorems.hex_5c.hex_9c.Thm_GlobalTheory_GtDict_shift
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_75.hex_c8.Thm_P2M_GlobalTheory_AnArc_shift_apply__29043617d48c
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution (k : ℕ) [NeZero k] (la : d.A.La)
    (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.qk k la).g.b) (DegPre.lineε k))) (hw : w.IsGen) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s t : Fam D ℂ k, PhiRel D ℂ k (d.qk k la) w s t →
      ∀ α, famFn d t (α + la.y) = c • d.A.shift k la α (famFn d s α) := by
  obtain ⟨c, hc, hv⟩ := exists_val_line d ((k : ℂ)⁻¹ • d.A.P0 la) w hw
  refine ⟨c, hc, fun s t h α => funext fun z => ?_⟩
  have hJ := good_chartAt D.P.isLB
  have e := (phiRel_iff globalFns_holds _ w hw s t).1 h (d.eX α) (d.eX (α + la.y)) (map_add d.eX _ _).symm
    _ (ptB d z) pt _ hJ
  set v := (k : ℂ)⁻¹ • d.A.P0 la with hvdef
  replace hv : _ = toStalk (c * (fr d 0 ^ k * (fr d v.2 ^ k)⁻¹)) := hv
  have e₁ : ptB d z ≫ DegPre.trPt D ℂ (d.qk k la).g.b = ptB d (z + v.2) := ptB_trPt d z v
  have e₂ : ptB d z ≫ fst _ _ ≫ (d.qk k la).g.b = d.u.ex v.2 := by
    rw [← Category.assoc, ptB_fst]; exact base_b d v
  rw [e₁, uVal, e₂, ptB_fst, ptB_prB, cPoint_eX, sval_fam, sval_fam] at e
  have e₃ := e.trans (congrArg₂ (· * ·) rfl (congrArg Units.val (congrArg₂ (· * ·) rfl (val_mul hJ _ _ _))))
  have e₄ : ((th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB) (d.u.ex (d.A.ct α)) (d.u.ex z) (d.u.ex v.2))⁻¹).val =
      toStalk (_)⁻¹ := Units.inv_eq_of_mul_eq_one_right (by
    rw [th_ex, ← map_mul, mul_inv_cancel₀, map_one]
    simp [frAt_ne_zero])
  rw [Units.val_mul, Units.val_mul, Units.val_mul, cubN_ex, e₄] at e₃
  have e₅ := toStalk.injective (e₃.trans (((map_mul _ _ _).trans (congrArg₂ (· * ·) rfl ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (map_mul _ _ _) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (val_coord d v α).symm hv.symm))))))).symm)
  have hb : k • v.2 = d.A.ct la.y + la.l := by
    rw [hvdef, Prod.smul_snd, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne k))]; rfl
  have f₁ := fr_period d la.l (z + d.A.ct (α + la.y))
  have f₂ := fr_period d la.l (d.A.ct (α + la.y))
  rw [add_comm z, d.A.ah_add, add_comm _ z] at f₁
  have a₁ : d.A.ct α + (d.A.ct la.y + la.l) + z = z + d.A.ct (α + la.y) + la.l := by rw [map_add]; abel
  have a₂ : d.A.ct α + (d.A.ct la.y + la.l) = d.A.ct (α + la.y) + la.l := by rw [map_add]; abel
  have a₃ : z + v.2 + d.A.ct α = d.A.ct α + z + v.2 := by abel
  rw [hb, a₁, a₂, a₃, f₁, f₂, add_comm v.2 z] at e₅
  have a₄ : v.1 α = (d.A.P0 la).1 α / k := by rw [hvdef, div_eq_inv_mul]; rfl
  rw [Pi.smul_apply, smul_eq_mul, AnArc.shift_apply', ← a₄, Complex.exp_neg]
  change _ = c * (_ * famFn d s α (z + v.2))
  have n := frAt_ne_zero d.u D.P.isLB
  have n₀ := n 0
  have n₁ := n z
  have n₂ := n v.2
  have n₃ := n (z + v.2)
  have n₄ := n (d.A.ct α)
  have n₅ := n (d.A.ct α + z)
  have n₆ := n (d.A.ct α + v.2)
  have n₇ := n (d.A.ct α + z + v.2)
  have n₈ := n (d.A.ct (α + la.y) + la.l)
  have n₉ := n (z + d.A.ct (α + la.y) + la.l)
  have m₁ := d.A.ah_ne_zero la.l (d.A.ct (α + la.y))
  have m₂ := Complex.exp_ne_zero (Real.pi * d.A.H z la.l)
  simp only [mul_pow, inv_pow] at e₅
  field_simp at e₅ ⊢
  linear_combination e₅
end GlobalTheory.AnPairing
