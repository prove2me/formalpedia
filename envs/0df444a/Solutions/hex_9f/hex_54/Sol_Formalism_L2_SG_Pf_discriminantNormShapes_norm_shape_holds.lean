-- Prove2me | solution 1 for Formalism.L2.SG.Pf.discriminantNormShapes.norm_shape_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:55:30.74736+00:00
-- url     : https://prove2.me/submissions/e78a0462-456c-42e0-96d1-1de697240dda

import Mathlib
import Definitions.hex_26.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscOntoOfShape
import Definitions.hex_0c.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscriminantNormShapesTer
import Theorems.hex_aa.hex_0f.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_gQ_mul_diagQ
import Theorems.hex_53.hex_36.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_diag_comm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_86.hex_13.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_conjTranspose
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_6d.hex_a7.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_star_mk
import Theorems.hex_7c.hex_4c.Thm_Formalism_HermitianLattices_Ext_L3_traceDeterminantCongruences_exists_trace_one
import Theorems.hex_b6.hex_24.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_diagQ_conjTranspose
import Theorems.hex_5b.hex_d4.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_eQ_conjTranspose
import Theorems.hex_15.hex_c3.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_eQ_mul_self
import Theorems.hex_03.hex_56.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_form_shift
import Theorems.hex_3f.hex_89.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_hom_shift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.discriminantNormShapes
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds Formalism.HermitianLattices.Ext.L3.traceDeterminantCongruences Formalism.HermitianLattices.Ext.L3.reductionMapsOfForms
  Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G5
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [Fact (IsFixF K F)] {m : ℕ}
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
namespace Formalism.L2.SG.Pf.discriminantNormShapes
theorem _root_.solution : NormShape := by
  intro K F _ _ _ _ _ _ _ hK 𝔭 h𝔭 m a ha k hk Y
  obtain ⟨⟨P, hPY⟩, ⟨W, hW⟩⟩ := Y.2
  have hF : IsFixF K F := Fact.out
  set H := diagQ K 𝔭 k a with hHdef
  set E := eQ K 𝔭 k a with hEdef
  set G := gQ K h𝔭 k a with hGdef
  set Y0 := Y.1 with hY0
  have hGH : G * H = 1 - E := gQ_mul_diagQ h𝔭 k a
  have hHE : H * E = E * H := diag_comm _ _
  have hHG : H * G = G * H := diag_comm _ _
  have hEE : E * E = E := eQ_mul_self 𝔭 k a
  have hE : Eᴴ = E := eQ_conjTranspose 𝔭 k a
  have hEE' : ∀ M : Matrix (Fin m) (Fin m) (𝓞 K ⧸ extP K 𝔭 ^ k), E * (E * M) = E * M :=
    fun M => by rw [← Matrix.mul_assoc, hEE]
  have hHh : Hᴴ = H := diagQ_conjTranspose 𝔭 k a
  have hE0E : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEE, sub_self]
  have hEE0 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hEE, sub_self]
  have hE0E0 : (1 - E) * (1 - E) = 1 - E := by rw [Matrix.sub_mul, Matrix.one_mul, hEE0, sub_zero]
  have hE0h : (1 - E)ᴴ = 1 - E := by rw [conjTranspose_sub, conjTranspose_one, hE]
  have hHE0 : H * (1 - E) = (1 - E) * H := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hHE]

  set ZA := (1 - Y0) * G with hZA
  have hY1 : Y0 + ZA * H = Y0 * E + (1 - E) := by
    rw [hZA, Matrix.mul_assoc, hGH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hP1 := hom_shift hPY ZA
  have hW1 := form_shift hPY hW ZA
  rw [hY1] at hP1 hW1
  rw [← hHdef] at hP1 hW1
  set P1 := P + H * ZA with hP1def
  set W1 := W + Pᴴ * ZA + ZAᴴ * P + ZAᴴ * H * ZA with hW1def
  set Y1 := Y0 * E + (1 - E) with hY1def
  clear_value ZA P1 W1 Y1
  have hY1E0 : Y1 * (1 - E) = 1 - E := by
    rw [hY1def, Matrix.add_mul, Matrix.mul_assoc, hEE0, Matrix.mul_zero, zero_add, hE0E0]
  have hE0Y1 : (1 - E) * Y1ᴴ = 1 - E := by
    have := congrArg conjTranspose hY1E0
    rwa [conjTranspose_mul, hE0h] at this

  have hoff : (1 - E) * Y1 * E = (1 - E) * W1 * E * H := by
    have h1 : (1 - E) * (Y1ᴴ * H * Y1 - H) * E = (1 - E) * H * Y1 * E := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE0Y1,
        Matrix.mul_assoc (1 - E) H E, hHE, ← Matrix.mul_assoc, hE0E, Matrix.zero_mul, sub_zero]
    rw [hW1] at h1
    have h2 : G * ((1 - E) * H) = 1 - E := by rw [← hHE0, ← Matrix.mul_assoc, hGH, hE0E0]
    calc (1 - E) * Y1 * E = G * ((1 - E) * H) * Y1 * E := by rw [h2]
      _ = G * ((1 - E) * H * Y1 * E) := by simp only [Matrix.mul_assoc]
      _ = G * ((1 - E) * (H * W1 * H) * E) := by rw [← h1]
      _ = G * ((1 - E) * H) * W1 * (H * E) := by simp only [Matrix.mul_assoc]
      _ = (1 - E) * W1 * E * H := by rw [h2, hHE]; simp only [Matrix.mul_assoc]

  set ZB := -((1 - E) * W1 * E) with hZB
  have hY2 : Y1 + ZB * H = E * Y0 * E + (1 - E) := by
    rw [hZB, Matrix.neg_mul, ← hoff, hY1def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, hEE, hE0E, Matrix.zero_mul]
    abel
  have hP2 := hom_shift hP1 ZB
  have hW2 := form_shift hP1 hW1 ZB
  rw [hY2] at hP2 hW2
  rw [← hHdef] at hP2 hW2
  set P2 := P1 + H * ZB with hP2def
  set W2 := W1 + P1ᴴ * ZB + ZBᴴ * P1 + ZBᴴ * H * ZB with hW2def
  set Y2 := E * Y0 * E + (1 - E) with hY2def
  clear_value ZB P2 W2 Y2

  have hY2E0 : (1 - E) * Y2 = 1 - E := by
    rw [hY2def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE0E, Matrix.zero_mul,
      Matrix.zero_mul, zero_add, hE0E0]
  have hY2E0' : Y2 * (1 - E) = 1 - E := by
    rw [hY2def, Matrix.add_mul, Matrix.mul_assoc, hEE0, Matrix.mul_zero, zero_add, hE0E0]
  have hE0Y2 : Y2ᴴ * (1 - E) = 1 - E := by
    have := congrArg conjTranspose hY2E0
    rwa [conjTranspose_mul, hE0h] at this
  have hE0Y2' : (1 - E) * Y2ᴴ = 1 - E := by
    have := congrArg conjTranspose hY2E0'
    rwa [conjTranspose_mul, hE0h] at this
  set X := Y2ᴴ * H * Y2 - H with hXdef
  clear_value X
  have hX0 : (1 - E) * X = 0 := by
    rw [hXdef, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE0Y2', ← hHE0,
      Matrix.mul_assoc, hY2E0, sub_self]
  have hX1 : X * (1 - E) = 0 := by
    rw [hXdef, Matrix.sub_mul, Matrix.mul_assoc, hY2E0', Matrix.mul_assoc, hHE0, ← Matrix.mul_assoc,
      hE0Y2, sub_self]
  have hEX : E * X = X := by
    have := hX0; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this; exact this.symm
  have hXE : X * E = X := by
    have := hX1; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this.symm
  have hXh : Xᴴ = X := by
    rw [hXdef, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hHh, Matrix.mul_assoc]
  have hA : H * (E * W2 * E) * H = X := by
    calc H * (E * W2 * E) * H = (H * E) * W2 * (E * H) := by simp only [Matrix.mul_assoc]
      _ = (E * H) * W2 * (H * E) := by rw [hHE]
      _ = E * (H * W2 * H) * E := by simp only [Matrix.mul_assoc]
      _ = X := by rw [← hW2, hEX, hXE]
  obtain ⟨t, ht⟩ := exists_trace_one hK hF h𝔭 k
  set θ := Ideal.Quotient.mk (extP K 𝔭 ^ k) t with hθ
  have hθ1 : θ + star θ = 1 := by
    rw [hθ, star_mk, ← map_add, ← map_one (Ideal.Quotient.mk (extP K 𝔭 ^ k)), Ideal.Quotient.eq]
    exact ht
  set A := E * W2 * E with hAdef
  clear_value A
  set W' := θ • A + star θ • Aᴴ with hW'def
  clear_value W'
  have hAh : H * Aᴴ * H = X := by
    have := congrArg conjTranspose hA
    rwa [conjTranspose_mul, conjTranspose_mul, hHh, hXh, ← Matrix.mul_assoc] at this
  have hW' : Y2ᴴ * H * Y2 - H = H * W' * H := by
    rw [← hXdef, hW'def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hA, hAh, ← add_smul, hθ1, one_smul]
  have hW'h : W'ᴴ = W' := by
    rw [hW'def, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_conjTranspose,
      star_star, add_comm]
  have hEAE : E * A * E = A := by
    rw [hAdef]; simp only [Matrix.mul_assoc, hEE, hEE']
  have hEAhE : E * Aᴴ * E = Aᴴ := by
    have := congrArg conjTranspose hEAE
    rwa [conjTranspose_mul, conjTranspose_mul, hE, ← Matrix.mul_assoc] at this
  have hW's : E * W' * E = W' := by
    rw [hW'def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hEAE, hEAhE]
  set P3 := (1 - E) + E * P2 * E with hP3def
  clear_value P3
  have hEY2E : E * Y2 * E = E * Y0 * E := by
    rw [hY2def, Matrix.mul_add, Matrix.add_mul, hEE0, Matrix.zero_mul, add_zero]
    simp only [Matrix.mul_assoc, hEE, hEE']
  have hP3H : P3 * H = H * Y2 := by
    have e1 : E * P2 * E * H = H * (E * Y0 * E) := by
      calc E * P2 * E * H = E * P2 * (E * H) := by simp only [Matrix.mul_assoc]
        _ = E * P2 * (H * E) := by rw [hHE]
        _ = E * (P2 * H) * E := by simp only [Matrix.mul_assoc]
        _ = E * (H * Y2) * E := by rw [hP2]
        _ = (E * H) * Y2 * E := by simp only [Matrix.mul_assoc]
        _ = (H * E) * Y2 * E := by rw [hHE]
        _ = H * (E * Y2 * E) := by simp only [Matrix.mul_assoc]
        _ = H * (E * Y0 * E) := by rw [hEY2E]
    rw [hP3def, Matrix.add_mul, e1, ← hHE0, hY2def, Matrix.mul_add]
    abel
  have hEP3 : E * P3 = E * P3 * E := by
    rw [hP3def, Matrix.mul_add, Matrix.add_mul, hEE0, Matrix.zero_mul]
    simp only [Matrix.mul_assoc, hEE, hEE', zero_add]
  have hP3E : P3 * E = E * P3 * E := by
    rw [hP3def, Matrix.add_mul, hE0E, zero_add, Matrix.mul_add, Matrix.add_mul, hEE0, Matrix.zero_mul,
      zero_add]
    simp only [Matrix.mul_assoc, hEE, hEE']
  refine ⟨Y2, P3, W', ZA + ZB, ?_, hP3H, hW', hW'h, hW's, hEP3, hP3E⟩
  rw [Matrix.add_mul, ← hY2, ← hY1]
  abel
end Formalism.L2.SG.Pf.discriminantNormShapes
