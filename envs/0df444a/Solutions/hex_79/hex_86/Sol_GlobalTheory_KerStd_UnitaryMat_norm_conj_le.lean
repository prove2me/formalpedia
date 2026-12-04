-- Prove2me | solution 1 for GlobalTheory.KerStd.UnitaryMat.norm_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:38:54.109345+00:00
-- url     : https://prove2.me/submissions/9992a679-95ad-4022-a99d-14358eba76a0

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_KerStd_UnitaryMat_norm_sigma_le
import Theorems.hex_32.hex_40.Thm_GlobalTheory_KerStd_UnitaryMat_frob
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_99.hex_fb.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_norm_sigma_le
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PadicPlaceBound_norm_int_le_one
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_PadicPlaceBound_norm_prime_padicComplex
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open Formalism.L2.KerInert.RepFrame (lamB lamBc LamONB)
open GlobalTheory.PadicPlaceBound (smallIdeal norm_int_le_one smallIdeal_isPrime norm_prime_padicComplex)
open scoped Pointwise
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.UnitaryMat
variable {D : D7} {p : ℕ} [Fact p.Prime]
variable (lam : Qbar →+* ℂ_[p]) {σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p} (hσ : UnrOK (MaximalUnramifiedExtension p) p σ) (hc : IsResidueClassZero D p) (h0 : hP D p = 0)
include hσ hc h0
namespace GlobalTheory.KerStd.UnitaryMat
theorem _root_.solution (z : Bool × HH D) {y : D.host.E} (hy : ‖rho D lam (tauPl D z) y‖ ≤ 1) :
    ‖rho D lam (tauPl D z) (D.host.conj y)‖ ≤ 1 := by
  obtain ⟨a, h1, h2⟩ := frob lam hσ hc h0 z y
  rw [← h2]
  exact norm_sigma_le hσ (by rw [h1]; exact hy)
end GlobalTheory.KerStd.UnitaryMat
