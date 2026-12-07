-- Prove2me | solution 1 for GlobalTheory.T.unramified_rankin_selberg_eq_L_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:19.618164+00:00
-- url     : https://prove2.me/submissions/d0655261-eff3-4b19-844e-da86865049c3

import Mathlib
import Definitions.hex_45.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactor
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_1c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_CompanionTheory_GL2Factorization_ZUSum_zU_eq_of_hasSum
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (W : GL (Fin 3) F → ℂ) (W' : GL (Fin 2) F → ℂ) (S S' : ℤ → ℤ → ℂ) (s R : ℂ), (∀ a b : ℤ, W (dg (unifUnit F ^ a) (unifUnit F ^ b) 1) = if b ≤ a ∧ 0 ≤ b then (residueCard F : ℂ) ^ (-a) * S a b else 0) → (∀ a b : ℤ, W' (d2 (unifUnit F ^ a) (unifUnit F ^ b)) = if b ≤ a then Spherical.sqrtQ F ^ (-(a - b)) * S' a b else 0) → HasSum (fun p : ℕ × ℕ => S ((p.1 + p.2 : ℕ) : ℤ) (p.2 : ℤ) * S' ((p.1 + p.2 : ℕ) : ℤ) (p.2 : ℤ) * ((residueCard F : ℂ) ^ (-s)) ^ (p.1 + 2 * p.2)) R → zU W W' s = R := by
  first | exact @GlobalTheory.CompanionTheory.GL2Factorization.ZUSum.zU_eq_of_hasSum | exact GlobalTheory.CompanionTheory.GL2Factorization.ZUSum.zU_eq_of_hasSum | (intros; apply GlobalTheory.CompanionTheory.GL2Factorization.ZUSum.zU_eq_of_hasSum <;> assumption)
end _root_.GlobalTheory.T
