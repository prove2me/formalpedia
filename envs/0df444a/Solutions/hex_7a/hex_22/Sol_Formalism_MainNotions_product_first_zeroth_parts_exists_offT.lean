-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.exists_offT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:15.528732+00:00
-- url     : https://prove2.me/submissions/6cd707d9-d024-49d7-991d-fc1109e988ff

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_0c.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_natCast_not_isUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_de.hex_a7.Thm_P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (D : D7) (u : D.what₂.Word) : ∃ w, ¬ OverT D u w := by
  obtain ⟨p, hp, hne⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ (D.mem u).A.T := by
    by_cases h : (D.mem u).A.T = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, fun h' => h h'.symm⟩
  have htop : Ideal.span {((p : ℕ) : 𝓞 D.what₂.LL)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact natCast_not_isUnit D.what₂.LL hp
  obtain ⟨P, hPmax, hPle⟩ := Ideal.exists_le_maximal _ htop
  have hpP : ((p : ℕ) : 𝓞 D.what₂.LL) ∈ P := hPle (Ideal.mem_span_singleton_self _)
  have hP0 : P ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpP
    exact hp.ne_zero (by exact_mod_cast hpP)
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 D.what₂.LL) := ⟨P, hPmax.isPrime, hP0⟩
  refine ⟨D.plEq.symm Q, fun hw => ?_⟩
  have hw' : D.what₂.places.resChar (D.plEq.symm Q) = (D.mem u).A.T := hw
  have h1 := D.val_resChar' (D.plEq.symm Q)
  rw [Equiv.apply_symm_apply, hw'] at h1
  have hTP : (((D.mem u).A.T : ℕ) : 𝓞 D.what₂.LL) ∈ P := by
    have : Q.valuation D.what₂.LL (algebraMap (𝓞 D.what₂.LL) D.what₂.LL (((D.mem u).A.T : ℕ) : 𝓞 D.what₂.LL)) < 1 := by
      rw [h1, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      have := D.what₂.places.ramIdx_pos (D.plEq.symm Q)
      omega
    exact (Q.valuation_lt_one_iff_mem _).mp this
  have hcop : IsCoprime ((p : ℕ) : ℤ) (((D.mem u).A.T : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp (D.mem u).A.T_prime).mpr hne)
  obtain ⟨a, b, hab⟩ := hcop
  have h2 : (a : 𝓞 D.what₂.LL) * ((p : ℕ) : 𝓞 D.what₂.LL) + (b : 𝓞 D.what₂.LL) * (((D.mem u).A.T : ℕ) : 𝓞 D.what₂.LL) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 D.what₂.LL) hab
  exact hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr (h2 ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hTP)))
end Formalism.MainNotions.product_first_zeroth_parts
