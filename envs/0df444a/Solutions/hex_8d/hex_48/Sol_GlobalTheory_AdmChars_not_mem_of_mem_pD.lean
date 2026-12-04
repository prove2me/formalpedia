-- Prove2me | solution 1 for GlobalTheory.AdmChars.not_mem_of_mem_pD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:51:35.288854+00:00
-- url     : https://prove2.me/submissions/ab7dc58d-99a6-4656-9030-4f1d71a2593d

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
open Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.TwistDet GlobalTheory.AntiRamConj
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.AdmChars
theorem _root_.solution (i : X.Tw) {v : PlE D.host} (hv : v ∈ X.pD i) : ((X.l i : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := by
  intro hl
  have h1 : v ∈ placesOver D.host.E (if X.l i = D.host.pde then D.host.pde' else D.host.pde) := by
    rw [← X.pD_eq i]; exact hv
  have key : ∀ p : ℕ, p.Prime → X.l i ≠ p → v ∉ placesOver D.host.E p := fun p hp hne h => by
    have hc : IsCoprime ((X.l i : ℕ) : 𝓞 D.host.E) (p : 𝓞 D.host.E) :=
      Nat.Coprime.cast ((Nat.coprime_primes Fact.out hp).2 hne)
    obtain ⟨a, b, e⟩ := hc
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (e ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hl) (v.asIdeal.mul_mem_left b h)))
  split_ifs at h1 with h
  · exact key _ D.host.pde'_prime (h ▸ D.host.pde_ne) h1
  · exact key _ D.host.pde_prime h h1
end GlobalTheory.AdmChars
