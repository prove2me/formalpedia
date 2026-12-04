-- Prove2me | solution 1 for GlobalTheory.BasePrimes.primes_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:49:34.085645+00:00
-- url     : https://prove2.me/submissions/ec77595b-c589-4db0-af76-8ff72e2e091b

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_85.hex_4b.Thm_GlobalTheory_BasePrimes_split_facts
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_BasePrimes_modEq_one_of_dvd
import Theorems.hex_3f.hex_2c.Thm_GlobalTheory_BasePrimes_conjO_conjO
import Theorems.hex_51.hex_c6.Thm_GlobalTheory_BasePrimes_finrank_E
import Theorems.hex_be.hex_46.Thm_GlobalTheory_BasePrimes_mem_Kq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_2c.hex_21.Thm_Formalism_L2_Col_Primes_PiGCong_g_cong
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_41.hex_80.Thm_GlobalTheory_Mem_Base_primes_piT_norm
import Theorems.hex_b6.hex_50.Thm_GlobalTheory_Mem_Pre_T_cond
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
namespace GlobalTheory.BasePrimes
theorem _root_.solution : ∀ (B : Base) (X : PreX B.toPre), (B.primes X).Ok ∧ (B.primes X).PiGCong := by
  intro B X
  have hG := fun i => split_facts B.fields.conjO (conjO_conjO B) (B.host.g_prime i) (finrank_E B)
    (GlobalTheory.HostSplit.split_of_one_mod B.R B.host _ (B.host.g_prime i) (B.g_cond i)).1 (B.primes_piG_norm X i)
  have hT := fun u => split_facts B.fields.conjO (conjO_conjO B) (B.T_prime u) (finrank_E B)
    (GlobalTheory.HostSplit.split_of_one_mod B.R B.host _ (B.T_prime u) (B.T_cond u)).1 (B.primes_piT_norm X u)
  refine ⟨?_, B.primes_piGCong X⟩
  refine
    { g_prime := B.host.g_prime
      piG_Kq := fun i => mem_Kq B (X.piG_K i)
      piG_norm := B.primes_piG_norm X
      piG_cop := fun i => (hG i).1
      vG_card := fun i => (hG i).2.2.1
      vG_norm := fun i => (hG i).2.2.2
      g_cong := (B.primes_piGCong X).g_cong (B.primes_piG_norm X)
      g_ne := B.host.g_ne
      T_prime := B.T_prime
      piT_Kq := fun u => mem_Kq B (X.piT_K u)
      piT_norm := B.primes_piT_norm X
      piT_cop := fun u => (hT u).1
      vT_card := fun u => (hT u).2.1.1
      vT_norm := fun u => (hT u).2.1.2
      piT_cong := X.piT_cong
      T_ne_g := fun u i hi => ?_ }
  have h1 := modEq_one_of_dvd B.fields.conjO (B.primes_piT_norm X u) (X.piT_cong u)
  have hd : B.host.g i ∣ B.host.QS * B.host.q * B.host.d * (B.host.g 0 * B.host.g 1) ^ 2 := by
    refine Dvd.dvd.mul_left (Dvd.dvd.pow ?_ two_ne_zero) _
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have h2 : B.host.g i ≡ 1 [MOD B.host.g i] := by
    have h3 := h1.of_dvd hd
    rwa [hi] at h3
  have h4 : B.host.g i ∣ 1 := (Nat.modEq_zero_iff_dvd.1 (h2.symm.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
  exact (B.host.g_prime i).one_lt.ne' (Nat.dvd_one.1 h4)
end GlobalTheory.BasePrimes
