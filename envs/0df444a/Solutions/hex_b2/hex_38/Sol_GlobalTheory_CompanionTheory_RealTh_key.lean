-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTh.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:16.062109+00:00
-- url     : https://prove2.me/submissions/68f1767d-731f-44c7-be0d-437a0a2cca38

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_CompanionTheory_RealTh_key_zero
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_CompanionTheory_RealTh_key_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh
namespace GlobalTheory.CompanionTheory.RealTh
theorem _root_.solution (n : ℤ) (a b c d r : ℝ) (hr : 0 < r) (hdet : a * d - b * c = 1) :
    (r : ℂ) * rWR a b c d (fun y => PhiInf n (y * r)) 1 =
      (r : ℂ) ^ (n.natAbs + 1) *
        ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2)) ^ (-((n.natAbs + 1 : ℕ) : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℂ) + Complex.I * ((a : ℂ) * (r : ℂ) ^ 2)) /
          ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2)))) := by
  by_cases hc : c = 0
  · exact key_zero n a b c d r hc hdet
  · exact key_ne n a b c d r hr hc hdet
end GlobalTheory.CompanionTheory.RealTh
