-- Prove2me | solution 1 for GlobalTheory.ProductJets.algLe_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:06.185358+00:00
-- url     : https://prove2.me/submissions/292f8b85-0187-4f2e-a9c4-e4ec79b2a575

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_58.hex_ad.Thm_GlobalTheory_ProductJets_AlgLe_inv_natCast
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_ProductJets_AlgLe_mul
import Theorems.hex_a8.hex_c2.Thm_GlobalTheory_ProductJets_AlgLe_of_isIntegral
import Theorems.hex_91.hex_01.Thm_GlobalTheory_ProductJets_coordL_sum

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
theorem solution {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (h : admG1 D)
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d r : ℕ}
    {b : Fin r → Matrix (Fin d) (Fin a) D.host.E} (hb : Orthonormal D b)
    {Y : Submodule (𝓞 D.host.E) (Matrix (Fin d) (Fin a) D.host.E)} (hY : LocBasis D p Y b)
    {y : Matrix (Fin d) (Fin a) D.host.E} (hy : y ∈ Y) (j : Fin r) :
    AlgLe lam (coordL (tor0 D cc δ) b j (embV D (tor0 D cc δ) y)) 1 := by
  obtain ⟨s, hs, c, hc⟩ := hY.2.2 y hy
  have hs0 : (s : ℂ) ≠ 0 := by
    rintro h0
    have : s = 0 := by exact_mod_cast h0
    subst this
    exact (Fact.out : p.Prime).one_lt.ne' (by simpa using hs)
  have h1 : embV D (tor0 D cc δ) y = ∑ k, ((s : ℂ)⁻¹ * D.host.φ₀ ((c k : D.host.K) : D.host.E)) •
      embV D (tor0 D cc δ) (b k) := by
    funext τ i i'
    have h2 := congrArg (fun M : Matrix (Fin d) (Fin a) D.host.E => embT D τ (M i i')) hc
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, map_mul, map_sum, map_natCast, h.1 τ] at h2
    simp only [embV, tor0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← h2]
    field_simp
  rw [h1, coordL_sum h.2 cc δ hb]
  have h3 : IsIntegral ℤ (D.host.φ₀ ((c j : D.host.K) : D.host.E)) :=
    (c j).isIntegral_coe.map (D.host.φ₀.comp (algebraMap D.host.K D.host.E)).toIntAlgHom
  simpa using (AlgLe.inv_natCast (lam := lam) hs).mul (AlgLe.of_isIntegral h3)
