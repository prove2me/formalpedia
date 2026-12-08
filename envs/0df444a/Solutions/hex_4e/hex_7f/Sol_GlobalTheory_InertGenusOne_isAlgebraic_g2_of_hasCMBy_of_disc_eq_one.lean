-- Prove2me | solution 1 for GlobalTheory.InertGenusOne.isAlgebraic_g2_of_hasCMBy_of_disc_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:40:47.917817+00:00
-- url     : https://prove2.me/submissions/d0d596c6-2ae2-4bb3-a41b-c7e2a2db7425

import Mathlib
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Theorems.hex_76.hex_b4.Thm_GlobalTheory_InertGenusOne_exists_transcendental_norm_gt
import Theorems.hex_c7.hex_d6.Thm_GlobalTheory_InertGenusOne_exists_ringEquiv_transcendental
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertGenusOne
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend PowerSeries Cardinal
open Formalism.L2.Th1.CM
namespace GlobalTheory.InertGenusOne
theorem _root_.solution (hGood : CM2) (d : ℕ) (L : PeriodPair) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    (hcm : HasCMBy d L) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (hpd : ¬ p ∣ d)
    (hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 1) : IsAlgebraic ℚ L.g₂ := by
  by_contra hz
  obtain ⟨t, ht, ht1⟩ := exists_transcendental_norm_gt p
  obtain ⟨ι, hι⟩ := exists_ringEquiv_transcendental p hz ht
  obtain ⟨g2, g3, -, -, n2, -, nd, μ, hμ, e2, e3⟩ := hGood d L hsq hd4 hcm p h5 hpd ι
  have hdμ : g2 ^ 3 - 27 * g3 ^ 2 = μ ^ 12 := by
    have h1 : ι (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = 1 := by rw [hdisc, map_one]
    rw [map_sub, map_mul, map_pow, map_pow, map_ofNat] at h1
    rw [e2, e3]
    linear_combination μ ^ 12 * h1
  rw [hdμ, norm_pow] at nd
  have hμ1 : ‖μ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (by norm_num)).1 nd
  rw [e2, norm_mul, norm_pow, hμ1, one_pow, one_mul, hι] at n2
  linarith
end GlobalTheory.InertGenusOne
