-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.piT_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:11.300956+00:00
-- url     : https://prove2.me/submissions/9f1ca993-fc6a-4532-8bce-0c159ecd648a

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_a5.hex_85.Thm_Formalism_L2_Col_Primes_Ok_absNorm_piT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Primes
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col.Primes
namespace Ok
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vT u) :
    Pr.piT u ∉ P.asIdeal ^ 2 := by
  classical
  intro hmem
  have hne := hPr.piT_ne_zero u
  have hT2 : 2 ≤ Pr.T u := (hPr.T_prime u).two_le
  have hQ : ∀ Q ∈ Pr.vT u, Q.asIdeal ∣ Ideal.span {Pr.piT u} := fun Q hQ' => by
    rw [Ideal.dvd_span_singleton]
    exact (mem_divs hne Q).1 hQ'
  have hmax : ∀ A B : HeightOneSpectrum (𝓞 X.E), A ≠ B → IsCoprime A.asIdeal B.asIdeal := by
    intro A B hAB
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne A.isMaximal B.isMaximal (fun h => hAB (HeightOneSpectrum.ext h))
  let g : HeightOneSpectrum (𝓞 X.E) → Ideal (𝓞 X.E) := fun Q => if Q = P then P.asIdeal ^ 2 else Q.asIdeal
  have hg : ∀ Q ∈ Pr.vT u, g Q ∣ Ideal.span {Pr.piT u} := by
    intro Q hQ'
    show (if Q = P then P.asIdeal ^ 2 else Q.asIdeal) ∣ _
    by_cases h : Q = P
    · rw [if_pos h, Ideal.dvd_span_singleton]
      exact hmem
    · rw [if_neg h]
      exact hQ Q hQ'
  have hcop : ((Pr.vT u : Finset (HeightOneSpectrum (𝓞 X.E))) : Set (HeightOneSpectrum (𝓞 X.E))).Pairwise
      (Function.onFun IsCoprime g) := by
    intro Q _ Q' _ hQQ'
    show IsCoprime (if Q = P then P.asIdeal ^ 2 else Q.asIdeal) (if Q' = P then P.asIdeal ^ 2 else Q'.asIdeal)
    by_cases h1 : Q = P
    · have h2 : Q' ≠ P := fun h => hQQ' (h1.trans h.symm)
      rw [if_pos h1, if_neg h2]
      exact (hmax P Q' (Ne.symm h2)).pow_left
    · by_cases h2 : Q' = P
      · rw [if_neg h1, if_pos h2]
        exact (hmax Q P h1).pow_right
      · rw [if_neg h1, if_neg h2]
        exact hmax Q Q' hQQ'
  have hdvd := Finset.prod_dvd_of_coprime hcop hg
  have hN := map_dvd Ideal.absNorm hdvd
  have hprod : ∀ Q ∈ Pr.vT u, Ideal.absNorm (g Q) = Pr.T u * (if Q = P then Pr.T u else 1) := by
    intro Q hQ'
    show Ideal.absNorm (if Q = P then P.asIdeal ^ 2 else Q.asIdeal) = _
    by_cases h : Q = P
    · rw [if_pos h, if_pos h, map_pow, hPr.vT_norm u P hP]
      ring
    · rw [if_neg h, if_neg h, hPr.vT_norm u Q hQ', mul_one]
  rw [map_prod, hPr.absNorm_piT hX u, Finset.prod_congr rfl hprod] at hN
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_eq', if_pos hP, hPr.vT_card u] at hN
  rw [← pow_succ] at hN
  have hle := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < Pr.T u)).1 hN
  omega
end Ok
end Formalism.L2.Col.Primes
