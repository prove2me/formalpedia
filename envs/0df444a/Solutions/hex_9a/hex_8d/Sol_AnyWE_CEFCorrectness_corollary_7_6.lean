-- Prove2me | solution 1 for AnyWE.CEFCorrectness.corollary_7_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T23:42:58.612626+00:00
-- url     : https://prove2.me/submissions/af8adb1b-c598-4ae9-9cf0-2c1a9e16196d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_02.Def_AnyWE_CEFCorrectness_WEPrime
import Definitions.hex_ae.hex_f3.Def_AnyWE_CEFCorrectness_CorrectnessProofs
import Theorems.hex_3b.hex_c6.Thm_AnyWE_CEFCorrectness_corollary_7_6_k2
import Theorems.hex_ad.hex_4e.Thm_AnyWE_CEFCorrectness_corollary_7_6_kge3
set_option autoImplicit false

theorem solution (n m : ℕ → ℕ) (hn : AnyWE.CEFCorrectness.IsPoly n)
    (hm : AnyWE.CEFCorrectness.IsPoly m)
    (RC : ∀ lam, AnyWE.CEFCorrectness.Circuit (n lam + m lam) 1)
    (hRC_wf : ∀ lam, (RC lam).WF)
    (hRC_poly : AnyWE.CEFCorrectness.PolyFamily (a := fun lam => n lam + m lam) (b := fun _ => 1) RC)
    (Com : AnyWE.CEFCorrectness.Commitment) (hCom : Com.IsCommitment)
    (G : AnyWE.CEFCorrectness.PRG) (hG : G.IsSecure)
    (NIWI : AnyWE.CEFCorrectness.NIWIScheme
      (AnyWE.CEFCorrectness.GateNIZK.orGateRel n m RC Com G))
    (hNIWI : NIWI.IsNIWI)
    (WE : AnyWE.CEFCorrectness.WEScheme
      (AnyWE.CEFCorrectness.GateNIZK.nizkRel n m RC Com G NIWI))
    (hWE : WE.IsWE)
    (k : ℕ) (hk : 2 ≤ k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    AnyWE.CEFCorrectness.Correctness.HasLCEFProofs RC
        (AnyWE.CEFCorrectness.WEPrime.scheme n m RC Com G NIWI WE) k (fun _ => ℓ) ∧
      AnyWE.CEFCorrectness.Correctness.HasLSamplerCEFProofs RC
        (AnyWE.CEFCorrectness.WEPrime.scheme n m RC Com G NIWI WE) k (fun _ => ℓ) := by
  by_cases hk2 : k = 2
  · subst k
    exact AnyWE.CEFCorrectness.corollary_7_6_k2 hk n m hn hm RC hRC_wf hRC_poly
      Com hCom G hG NIWI hNIWI WE hWE ℓ hℓ
  · have hk3 : 3 ≤ k := by omega
    exact AnyWE.CEFCorrectness.corollary_7_6_kge3 k hk3 n m hn hm RC hRC_wf hRC_poly
      Com hCom G hG NIWI hNIWI WE hWE ℓ hℓ
