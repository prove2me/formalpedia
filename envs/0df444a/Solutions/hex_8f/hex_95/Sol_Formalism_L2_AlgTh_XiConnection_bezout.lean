-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiConnection.bezout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:02:22.43274+00:00
-- url     : https://prove2.me/submissions/d12ebced-755f-46f6-b6cb-e424ec9c20bd

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_91.hex_f8.Thm_Formalism_L2_AlgTh_XiConnection_trace_eq
import Theorems.hex_c8.hex_25.Thm_Formalism_L2_AlgTh_XiConnection_not_dvd_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiConnection
namespace Formalism.L2.AlgTh.XiConnection
theorem _root_.solution {n : Type} (Λ : AddSubgroup (n → ℂ)) {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ d) (π : ℂ)
    (hπ : IsQInt d π) (hππ : π * conj π = p) (hcΛ : ∀ x ∈ Λ, conj π • x ∈ Λ) :
    ∃ u w : ℂ, (∀ x ∈ Λ, u • x ∈ Λ) ∧ (∀ x ∈ Λ, w • x ∈ Λ) ∧ u * π + w * conj π = 1 := by
  obtain ⟨m, k, hmk⟩ := hπ
  have hT := not_dvd_trace hp hp2 hpd m k (hmk ▸ hππ)
  have hcop : IsCoprime (p : ℤ) (2 * m + k) :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).2 hT
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨(b : ℂ) + (a : ℂ) * conj π, (b : ℂ), ?_, ?_, ?_⟩
  · intro x hx
    rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact Λ.add_mem (Λ.zsmul_mem hx b) (Λ.zsmul_mem (hcΛ x hx) a)
  · intro x hx
    rw [Int.cast_smul_eq_zsmul]
    exact Λ.zsmul_mem hx b
  · have htr := trace_eq d m k
    rw [← hmk] at htr
    have h1 : ((a * p + b * (2 * m + k) : ℤ) : ℂ) = 1 := by exact_mod_cast hab
    push_cast at h1 htr
    linear_combination (b : ℂ) * htr + (a : ℂ) * hππ + h1
end Formalism.L2.AlgTh.XiConnection
