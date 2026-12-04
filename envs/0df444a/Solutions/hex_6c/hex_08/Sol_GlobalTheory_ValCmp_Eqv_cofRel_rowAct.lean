-- Prove2me | solution 1 for GlobalTheory.ValCmp.Eqv.cofRel_rowAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:10.364144+00:00
-- url     : https://prove2.me/submissions/6785fd62-8a6a-4c65-a8e7-13951bf6d56d

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Theorems.hex_bd.hex_15.Thm_GlobalTheory_ValCmp_Eqv_rowAct_smul_matrix
import Theorems.hex_e3.hex_6d.Thm_GlobalTheory_ValCmp_Eqv_rowAct_det_genM
import Theorems.hex_35.hex_ac.Thm_GlobalTheory_ValCmp_Eqv_rowAct_transpose_cofAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
noncomputable section
open GlobalTheory GlobalTheory.ValCmp GlobalTheory.ValCmp.Eqv
namespace GlobalTheory.ValCmp.Eqv
theorem _root_.solution : ∀ (K : Type) [Field K] (m : ℕ) (ν : Fin (m + 1) → ℕ) (h : Matrix (Fin (m + 1)) (Fin (m + 1)) K), IsUnit h.det → ∀ f ∈ dualWeyl K (m + 1) (m + 1) ν, ∀ g : MP K (m + 1), CofRel K m ν f g → CofRel K m ν (rowAct K h⁻¹ f) (h.det ^ (-(ν 0 : ℤ)) • rowAct K h.transpose g) := by
  intro K _ m ν h hh f hf g hfg
  have hd : h.det ≠ 0 := hh.ne_zero
  have hadj : h.adjugate = h.det • h⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd, one_smul]
  have hle : ν 0 ≤ ∑ i, ν i := Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  unfold CofRel at hfg ⊢
  have h1 := congrArg (rowAct K h.transpose) hfg
  rw [rowAct_transpose_cofAct, hadj, rowAct_smul_matrix _ _ _ hf.1, map_smul, map_mul, map_pow, rowAct_det_genM,
    Matrix.det_transpose, mul_pow, ← C_pow, mul_assoc, ← smul_eq_C_mul] at h1
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  rw [he, Nat.add_sub_cancel_left] at h1 ⊢
  rw [pow_add, mul_comm (h.det ^ ν 0), mul_smul] at h1
  have h2 : _ = _ := smul_right_injective _ (pow_ne_zero e hd) h1
  rw [mul_smul_comm, h2, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hd), one_smul]
end GlobalTheory.ValCmp.Eqv
