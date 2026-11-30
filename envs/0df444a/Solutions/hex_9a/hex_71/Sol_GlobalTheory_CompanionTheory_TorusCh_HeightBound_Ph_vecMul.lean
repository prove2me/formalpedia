-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.HeightBound.Ph_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:23.592072+00:00
-- url     : https://prove2.me/submissions/31a3fdf6-44e5-4bbd-8e2e-38786cfe4ddc

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_55.hex_c4.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_vecMul_Ph
import Theorems.hex_41.hex_c7.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_Ph_comm
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_CompanionTheory_TorusCh_HeightBound_eq_zero_of_vecMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.HeightBound
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {v : Fin n → K} {h : Fin n → K[X]} {γ : Matrix (Fin n) (Fin n) K}
namespace GlobalTheory.CompanionTheory.TorusCh.HeightBound
theorem _root_.solution (hs : ∀ j, (Pi.single j 1 : Fin n → K) = v ᵥ* aeval γ (h j))
    (A : Matrix (Fin n) (Fin n) R) (hA : A * γ.map (algebraMap K R) = γ.map (algebraMap K R) * A)
    (z : Fin n → R) : Ph h γ (z ᵥ* A) = Ph h γ z * A := by
  rw [← sub_eq_zero]
  refine eq_zero_of_vecMul hs _ ?_ ?_
  · rw [sub_mul, mul_sub, Ph_comm, mul_assoc, hA, ← mul_assoc, ← mul_assoc, Ph_comm]
  · rw [Matrix.vecMul_sub, vecMul_Ph hs, ← Matrix.vecMul_vecMul, vecMul_Ph hs, sub_self]
end GlobalTheory.CompanionTheory.TorusCh.HeightBound
