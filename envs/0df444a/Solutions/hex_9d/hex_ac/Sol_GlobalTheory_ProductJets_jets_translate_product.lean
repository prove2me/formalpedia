-- Prove2me | solution 1 for GlobalTheory.ProductJets.jets_translate_product
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:34:16.38571+00:00
-- url     : https://prove2.me/submissions/51449536-4644-453f-bddc-0bf46f043a23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_ProductJets_U_pullB
import Theorems.hex_50.hex_e8.Thm_GlobalTheory_ProductJets_algLe_coord
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_ProductJets_algLe_iteratedFDeriv_prod
import Theorems.hex_5b.hex_2d.Thm_GlobalTheory_ProductJets_differentiable_U1
import Theorems.hex_6b.hex_c2.Thm_GlobalTheory_ProductJets_exists_coord_of_mem_LaB
import Theorems.hex_67.hex_58.Thm_GlobalTheory_T_torsionTranslate_theta_jets_denominator_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProductJets
variable {D : D7}
theorem solution : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → Nat.Coprime (Ideal.absNorm cc) p → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a d r : ℕ) (b : Fin r → Matrix (Fin d) (Fin a) D.host.E), OnB D b → LocBasis D p (YYl D (stdL D a) (stdL D d)) b → ∀ (s : VC D a d) (Nn : ℕ), 0 < Nn → Nn • s ∈ LaB D (tor0 D cc δ) b → (p ∣ Nn → SplitIn D p) → ∀ (n : ℕ) (y : Fin n → Matrix (Fin d) (Fin a) D.host.E), (∀ i, y i ∈ YYl D (stdL D a) (stdL D d)) → iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)) ∈ Qbar ∧ ‖lamC lam (iteratedFDeriv ℂ n (U D (tor0 D cc δ) s (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0))) 0 (fun i => embV D (tor0 D cc δ) (y i)))‖ ≤ (‖(Nn : ℂ_[p])‖⁻¹) ^ n * (if p = D.host.d then (p : ℝ) ^ ((n : ℝ) / 4) else 1) := by
  intro D hI p _ lam cc δ hC hcop t0 ht0 a d r b hb hY s Nn hN hs hsp n y hy
  obtain ⟨w, hw, hsw⟩ := exists_coord_of_mem_LaB _ hs
  have hN0 : (Nn : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs' : s = ∑ k, ((Nn : ℂ)⁻¹ * w k) • embV D (tor0 D cc δ) (b k) := by
    simp only [mul_smul, ← Finset.smul_sum, ← hsw]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hsg := (GlobalTheory.OddTheta.sgStar_laws _ (GlobalTheory.CurveLattice.lattice_of_curve D hI.g1 cc δ hC).1).1.1
  have hth : Differentiable ℂ (GL3Theta.th0 (lamOf D cc δ) t0) :=
    (differentiable_U1 _ _ hsg).div_const _
  set A : ℝ := ‖(Nn : ℂ_[p])‖⁻¹ * (if p = D.host.d then (p : ℝ) ^ ((1 : ℝ) / 4) else 1) with hA
  have hAk : ∀ k : ℕ, (‖(Nn : ℂ_[p])‖⁻¹) ^ k * (if p = D.host.d then (p : ℝ) ^ ((k : ℝ) / 4) else 1) =
      A ^ k := by
    intro k
    rw [hA, mul_pow]
    congr 1
    split_ifs
    · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 1
      ring
    · simp
  have hA0 : 0 ≤ A := by
    rw [hA]
    split_ifs <;> positivity
  rw [hs', U_pullB hI.g1.2 cc δ hb.1, hAk]
  have key := algLe_iteratedFDeriv_prod (lam := lam) (coordL (tor0 D cc δ) b) (A := A) n
    (fun j => U1 (lamOf D cc δ) ((Nn : ℂ)⁻¹ * w j) (GL3Theta.th0 (lamOf D cc δ) t0)) (fun _ => 1)
    (fun j => differentiable_U1 _ _ hth) (fun j k => by
      rw [one_mul, ← hAk]
      refine GlobalTheory.T.torsionTranslate_theta_jets_denominator_bound D hI p lam cc δ hC hcop t0 ht0 _ Nn hN ?_ hsp k
      rw [mul_inv_cancel_left₀ hN0]
      exact hw j) hA0 (fun i => embV D (tor0 D cc δ) (y i))
    fun i j => algLe_coord lam hI.g1 cc δ hb.1 hY (hy i) j
  simpa [AlgLe] using key
