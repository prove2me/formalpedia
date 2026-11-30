-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:13:22.893621+00:00
-- url     : https://prove2.me/submissions/3d5beb18-e428-497b-9b07-bca195b02747

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (m : ℕ) (hm : 1 ≤ m) {Ix : Type}
    (r : Ix → Fin g → ℂ) (hrep : ∀ w : Fin g → ℂ, (m : ℂ) • w ∈ Λ → ∃ i, w - r i ∈ Λ) :
    ∃ (J : Type) (_ : Fintype J) (s : J → Ix), Fintype.card J = (m ^ 2) ^ g ∧
      ∀ a b, r (s a) - r (s b) ∈ Λ → a = b := by
  haveI : IsZLattice ℝ Λ := ⟨hs⟩
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let b0 := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 2 * g := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, Module.finrank_pi_fintype]
    simp [mul_comm]
  let v : (Module.Free.ChooseBasisIndex ℤ Λ → Fin m) → Λ := fun a => ∑ k, ((a k : ℕ) : ℤ) • b0 k
  have hv : ∀ a k, b0.repr (v a) k = ((a k : ℕ) : ℤ) := fun a k => by
    have := b0.repr_sum_self (fun k => ((a k : ℕ) : ℤ))
    exact congrFun this k
  have hmem : ∀ a, (m : ℂ) • ((m : ℂ)⁻¹ • (v a : Fin g → ℂ)) ∈ Λ := fun a => by
    rw [smul_smul, mul_inv_cancel₀ hmc, one_smul]
    exact (v a).2
  choose s hs' using fun a => hrep _ (hmem a)
  refine ⟨_, inferInstance, s, ?_, fun a b hab => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, hcard, pow_mul]
  · have h1 : (m : ℂ)⁻¹ • ((v a : Fin g → ℂ) - (v b : Fin g → ℂ)) ∈ Λ := by
      have := Λ.sub_mem (Λ.add_mem (hs' a) hab) (hs' b)
      convert this using 1
      rw [smul_sub]
      abel
    have h2 : v a - v b = (m : ℤ) • (⟨_, h1⟩ : Λ) := by
      apply Subtype.ext
      have e : ∀ y : Fin g → ℂ, (m : ℤ) • ((m : ℂ)⁻¹ • y) = y := fun y => by
        ext i
        simp [mul_inv_cancel_left₀ hmc]
      simp only [Submodule.coe_sub, Submodule.coe_smul]
      exact (e _).symm
    funext k
    have h3 := congrArg (fun y => b0.repr y k) h2
    simp only [map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      hv, smul_eq_mul] at h3
    have h4 : ((a k : ℕ) : ℤ) - ((b k : ℕ) : ℤ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ⟨_, h3⟩ ?_
      have := (a k).2
      have := (b k).2
      rw [abs_lt]
      omega
    exact Fin.ext (by omega)
end GlobalTheory.CompanionTheory.ThetaSpan
