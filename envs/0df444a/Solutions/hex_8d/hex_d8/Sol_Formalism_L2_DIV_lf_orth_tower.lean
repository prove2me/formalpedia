-- Prove2me | solution 1 for Formalism.L2.DIV.lf_orth_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:48:37.542806+00:00
-- url     : https://prove2.me/submissions/7b89ddeb-55ad-4548-abd1-db760062e30c

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_e2.hex_0c.Thm_Formalism_L2_DIV_orthogonal_tower_projection
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [StarRing K] {n a b d : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (H : Matrix (Fin n) (Fin n) K) (L : Matrix (Fin n) (Fin a) K) (Lp : Matrix (Fin a) (Fin n) K)
    (V : Matrix (Fin n) (Fin b) K) (Vp : Matrix (Fin b) (Fin n) K)
    (Z : Matrix (Fin b) (Fin d) K) (Q : Matrix (Fin d) (Fin b) K) (c : K) (hc : c ≠ 0)
    (b2 : Vᴴ * H * (1 - V * Vp) = 0) (c2 : Zᴴ * (c • (Vᴴ * H * V)) * (1 - Z * Q) = 0)
    (hd : L * Lp * V = V) :
    (Lp * (V * Z))ᴴ * (c • (Lᴴ * H * L)) * (1 - (Lp * (V * Z)) * (Q * Vp * L)) = 0 := by
  have hW : L * (Lp * V) = V := by rw [← Matrix.mul_assoc]; exact hd
  have h1 : (Lp * V)ᴴ * (Lᴴ * H * L) = Vᴴ * H * L := by
    conv_rhs => rw [← hW]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e1 : Vᴴ * H * (V * Vp) = Vᴴ * H := by
    have h := b2
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  have hb : (Lp * V)ᴴ * (Lᴴ * H * L) * (1 - Lp * V * (Vp * L)) = 0 := by
    rw [h1, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
    calc Vᴴ * H * L = Vᴴ * H * (V * Vp) * L := by rw [e1]
      _ = Vᴴ * H * (L * (Lp * V)) * Vp * L := by rw [hW, Matrix.mul_assoc (Vᴴ * H) V Vp]
      _ = Vᴴ * H * L * (Lp * V * (Vp * L)) := by simp only [Matrix.mul_assoc]
  have h2 : (Lp * V)ᴴ * (Lᴴ * H * L) * (Lp * V) = Vᴴ * H * V := by
    rw [h1, Matrix.mul_assoc (Vᴴ * H) L (Lp * V), hW]
  have hc2 : Zᴴ * (c • ((Lp * V)ᴴ * (Lᴴ * H * L) * (Lp * V))) * (1 - Z * Q) = 0 := by
    rw [h2]; exact c2
  have key := orthogonal_tower_projection (Lᴴ * H * L) (Lp * V) (Vp * L) Z Q c hc hb hc2
  have e : (Lp * (V * Z))ᴴ * (c • (Lᴴ * H * L)) * (1 - Lp * (V * Z) * (Q * Vp * L)) =
      c • ((Lp * V * Z)ᴴ * (Lᴴ * H * L) * (1 - Lp * V * Z * Q * (Vp * L))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [e, key, smul_zero]
end Formalism.L2.DIV
