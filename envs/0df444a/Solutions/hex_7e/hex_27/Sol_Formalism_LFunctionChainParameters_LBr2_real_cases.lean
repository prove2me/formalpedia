-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.real_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:00:25.139302+00:00
-- url     : https://prove2.me/submissions/bc3a441f-61ff-4c4f-bf35-e04bbb44ef12

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_f0.hex_a6.Thm_Formalism_LFunctionChainParameters_LBr2_sameChar_prim
import Theorems.hex_28.hex_ed.Thm_Formalism_LFunctionChainParameters_LBr2_twist_primitive
import Theorems.hex_ea.hex_17.Thm_Formalism_LFunctionChainParameters_LBr2_tw_lift
import Theorems.hex_3f.hex_a1.Thm_Formalism_LFunctionChainParameters_LBr2_psi_pm
import Theorems.hex_8e.hex_dc.Thm_Formalism_LFunctionChainParameters_LBr2_dirChar_prod
import Theorems.hex_8b.hex_29.Thm_Formalism_LFunctionChainParameters_LBr2_compQ_one
import Theorems.hex_60.hex_61.Thm_Formalism_LFunctionChainParameters_LBr2_compD_one
import Theorems.hex_34.hex_04.Thm_Formalism_LFunctionChainParameters_LBr2_compQ_neg
import Theorems.hex_ff.hex_34.Thm_Formalism_LFunctionChainParameters_LBr2_compD_neg
import Theorems.hex_87.hex_d3.Thm_Formalism_LFunctionChainParameters_LHost_HostHyp_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
variable {e q d : ℕ} [Fact q.Prime] [Fact d.Prime]
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution (h : FrobeniusOrbits.HostHyp q d) (ψ : AddChar (E0 × HA e) ℂ) {t : ℕ} (θ : DirichletCharacter ℂ t)
    (ht : t ∣ 2 ^ (e + 2)) (hθ : θ.IsPrimitive)
    (h2 : ∀ u : (ZMod (hostN e q d))ˣ, changeLevel (ht.trans (two_dvd_hostN e q d)) θ (u : ZMod _)
      = ψ ((0, 0), Additive.ofMul (FrobeniusOrbits.hcl e (ZMod.unitsMap (two_dvd_hostN e q d) u)))) :
    dirChar (recMap e q d) ψ = changeLevel (ht.trans (two_dvd_hostN e q d)) θ ∨
    SameChar (chiOf e q d ψ) (tw θ q) ∨ SameChar (chiOf e q d ψ) (tw θ d) ∨
    SameChar (chiOf e q d ψ) (tw (tw θ q) d) := by
  obtain ⟨hq2, hd2, hqd⟩ := HostHyp_ne h
  have cq : q.Coprime t := Nat.Coprime.coprime_dvd_right ht
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes h.1 Nat.prime_two).2 hq2))
  have cd : d.Coprime t := Nat.Coprime.coprime_dvd_right ht
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes h.2.1 Nat.prime_two).2 hd2))
  have pq := (twist_primitive.2 t θ q hθ hq2 cq).1
  have pd := (twist_primitive.2 t θ d hθ hd2 cd).1
  have pqd := (twist_primitive.2 (t * q) (tw θ q) d pq hd2
    (Nat.Coprime.mul_right cd ((Nat.coprime_primes h.2.1 h.1).2 hqd.symm))).1
  obtain ⟨c, hc⟩ := ht
  have dq : t * q ∣ hostN e q d := ⟨c * d, by unfold hostN; rw [hc]; ring⟩
  have dd : t * d ∣ hostN e q d := ⟨c * q, by unfold hostN; rw [hc]; ring⟩
  have dqd : t * q * d ∣ hostN e q d := ⟨c, by unfold hostN; rw [hc]; ring⟩
  have z1 : (((0, 1), 0) : E0 × HA e) + ((0, 1), 0) = 0 :=
    Prod.ext (Prod.ext (by simp) (show (1 : ZMod 2) + 1 = 0 by decide)) (by simp)
  have z2 : (((1, 0), 0) : E0 × HA e) + ((1, 0), 0) = 0 :=
    Prod.ext (Prod.ext (show (1 : ZMod 2) + 1 = 0 by decide) (by simp)) (by simp)
  rcases psi_pm ψ _ z1 with eq1 | eq1 <;> rcases psi_pm ψ _ z2 with ed1 | ed1
  · left
    rw [dirChar_prod ψ _ 1 1 h2 (compQ_one ψ eq1) (compD_one ψ ed1), mul_one, mul_one]
  · right; right; left
    refine sameChar_prim _ dd _ pd ?_
    rw [tw_lift, dirChar_prod ψ _ 1 _ h2 (compQ_one ψ eq1) (compD_neg ψ ed1), mul_one]
  · right; left
    refine sameChar_prim _ dq _ pq ?_
    rw [tw_lift, dirChar_prod ψ _ _ 1 h2 (compQ_neg ψ eq1) (compD_one ψ ed1), mul_one]
  · right; right; right
    refine sameChar_prim _ dqd _ pqd ?_
    rw [tw_lift, tw_lift, dirChar_prod ψ _ _ _ h2 (compQ_neg ψ eq1) (compD_neg ψ ed1)]
end Formalism.LFunctionChainParameters.LBr2
