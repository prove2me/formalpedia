-- Prove2me | solution 1 for PositivityTheory.Xgn.A_summand_of_quot.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:59.665293+00:00
-- url     : https://prove2.me/submissions/e904e8d6-1b8a-41ab-ae8c-08fcd927acb4

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Theorems.hex_b7.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_exists_charts
import Theorems.hex_42.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_exists_pow_cover
import Theorems.hex_54.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_expand
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_72.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_pow_mul_mem
import Theorems.hex_45.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_pow_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace PositivityTheory.Xgn.A_summand_of_quot
theorem _root_.solution {r : ℕ} {L : AddSubgroup E} (h : LocFree R r L) :
    Module.finrank Ω E = r ∧ ∃ (k : ℕ) (φ : Fin k × Fin r → Module.Dual Ω E) (v : Fin k × Fin r → E),
      (∀ i, v i ∈ L) ∧ (∀ i, ∀ e ∈ L, φ i e ∈ R) ∧ ∀ e, ∑ i, φ i e • v i = e := by
  have h' : LocFree R r (toSub R L h.1).toAddSubgroup := h
  refine ⟨(LocFreeProj.main R r (toSub R L h.1) h').2.2.1, ?_⟩
  obtain ⟨k, f, c, B, hsum, hgen, hcoord⟩ := LocFreeProj.exists_charts h'
  choose n0 hn0 using hgen
  have hs : ∀ j q, ((f j : Ω) ^ (Finset.univ.sup fun i : Fin k × Fin r => n0 i.1 i.2)) • B j q ∈ toSub R L h.1 :=
    fun j q => LocFreeProj.pow_smul_mem (f j)
      (Finset.le_sup (f := fun i : Fin k × Fin r => n0 i.1 i.2) (Finset.mem_univ (j, q))) (hn0 j q)
  generalize hN0 : (Finset.univ.sup fun i : Fin k × Fin r => n0 i.1 i.2) = N0 at hs
  have hP0 : ∀ (l : Fin k) (p : Fin r) (jq : Fin k × Fin r),
      ∃ n, (f l : Ω) ^ n * (B l).repr ((f jq.1 : Ω) ^ N0 • B jq.1 jq.2) p ∈ R :=
    fun l p jq => hcoord l p _ (hs jq.1 jq.2)
  choose nP hnP using hP0
  have hbound : ∀ e ∈ toSub R L h.1, ∀ l p,
      (f l : Ω) ^ (Finset.univ.sup fun i : Fin k × Fin r × (Fin k × Fin r) => nP i.1 i.2.1 i.2.2) * (B l).repr e p ∈ R := by
    intro e he l p
    choose m hm using fun (jq : Fin k × Fin r) => hcoord jq.1 jq.2 e he
    obtain ⟨d, hd⟩ := LocFreeProj.exists_pow_cover f c hsum (Finset.univ.sup m + N0)
    have hexp := LocFreeProj.expand f d B (Finset.univ.sup m) N0 hd e
    have key : (B l).coord p e = ∑ i : Fin k × Fin r,
        ((d i.1 : Ω) * ((f i.1 : Ω) ^ (Finset.univ.sup m) * (B i.1).repr e i.2)) *
          (B l).coord p ((f i.1 : Ω) ^ N0 • B i.1 i.2) := by
      conv_lhs => rw [← hexp]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [← Module.Basis.coord_apply, key, Finset.mul_sum]
    refine R.sum_mem fun i _ => ?_
    rw [mul_left_comm]
    refine R.mul_mem (R.mul_mem (d i.1).2
      (LocFreeProj.pow_mul_mem (f i.1) (Finset.le_sup (Finset.mem_univ i)) (hm i))) ?_
    rw [Module.Basis.coord_apply]
    exact LocFreeProj.pow_mul_mem (f l)
      (Finset.le_sup (f := fun i : Fin k × Fin r × (Fin k × Fin r) => nP i.1 i.2.1 i.2.2)
        (Finset.mem_univ (l, p, i))) (hnP l p i)
  generalize (Finset.univ.sup fun i : Fin k × Fin r × (Fin k × Fin r) => nP i.1 i.2.1 i.2.2) = P at hbound
  obtain ⟨d', hd'⟩ := LocFreeProj.exists_pow_cover f c hsum (P + N0)
  refine ⟨k, fun i => ((d' i.1 : Ω) * (f i.1 : Ω) ^ P) • (B i.1).coord i.2,
    fun i => (f i.1 : Ω) ^ N0 • B i.1 i.2, fun i => hs i.1 i.2, ?_, ?_⟩
  · intro i e he
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    rw [mul_assoc]
    exact R.mul_mem (d' i.1).2 (hbound e he i.1 i.2)
  · intro e
    have hx := LocFreeProj.expand f d' B P N0 hd' e
    convert hx using 2 with i
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, mul_assoc]
end PositivityTheory.Xgn.A_summand_of_quot
