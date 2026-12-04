-- Prove2me | solution 1 for GlobalTheory.teichmuller_distinguished_span_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:31.62768+00:00
-- url     : https://prove2.me/submissions/ccef4ddc-5bba-4690-9063-738617f73a6f

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_7e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedRegularSequenceStatement
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_mem_span_singleton_pow_smul_top_iff_dvd
import Theorems.hex_71.hex_f2.Thm_GlobalTheory_T_teichmuller_distinguished_regular_sequence
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_T_wittVector_teichmuller_isAdicComplete_of_perfect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [CharP O l]
  [PerfectRing O l] (x : O) (e : ℕ) (w E' : WittVector l O)
namespace GlobalTheory
theorem _root_.solution (hx : x ≠ 0) (he : 0 < e) (hw : IsUnit w)
    (hE : E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w)
    (hc : IsAdicComplete (Ideal.span {x}) O) (a : WittVector l O)
    (h : ∀ k : ℕ, ∃ c : WittVector l O, a - WittVector.teichmuller l x ^ k * c ∈ Ideal.span {E'}) :
    a ∈ Ideal.span {E'} := by
  set T := WittVector.teichmuller l x with hTdef
  have hcT := (GlobalTheory.T.wittVector_teichmuller_isAdicComplete_of_perfect l O x hx hc).1
  have hreg := GlobalTheory.T.teichmuller_distinguished_regular_sequence l O x e w E' hx he hw hE
  choose c hc' using h
  have hb : ∀ k, ∃ b : WittVector l O, a = E' * b + T ^ k * c k := by
    intro k
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hc' k)
    exact ⟨b, by rw [← hb]; ring⟩
  choose b hb using hb
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → b m ≡ b n [SMOD (Ideal.span {T} ^ m • ⊤ : Submodule (WittVector l O) (WittVector l O))] := by
    intro m n hmn
    rw [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff_dvd]
    apply (hreg m _).1
    refine ⟨c n * T ^ (n - m) - c m, ?_⟩
    have h1 := (hb m).symm.trans (hb n)
    have h2 : T ^ n = T ^ m * T ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [h2] at h1
    linear_combination h1
  obtain ⟨L, hL⟩ := hcT.toIsPrecomplete.prec hcauchy
  have hzero : a - E' * L = 0 := by
    apply hcT.toIsHausdorff.haus
    intro n
    rw [SModEq.sub_mem, sub_zero, mem_span_singleton_pow_smul_top_iff_dvd]
    have hn := hL n
    rw [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff_dvd] at hn
    obtain ⟨d, hd⟩ := hn
    refine ⟨E' * d + c n, ?_⟩
    rw [hb n]
    linear_combination E' * hd
  rw [Ideal.mem_span_singleton]
  exact ⟨L, by linear_combination hzero⟩
end GlobalTheory
