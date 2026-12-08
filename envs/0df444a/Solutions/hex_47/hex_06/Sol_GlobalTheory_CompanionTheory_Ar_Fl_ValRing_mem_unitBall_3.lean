-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Fl.ValRing.mem_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:42.601756+00:00
-- url     : https://prove2.me/submissions/42258952-939c-448b-8095-6ff8ecb53d8e

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])
theorem solution {a : K} : a ∈ unitBall j ↔ ‖j a‖ ≤ 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold unitBall; first | tauto | simp_all | grind | aesop)
