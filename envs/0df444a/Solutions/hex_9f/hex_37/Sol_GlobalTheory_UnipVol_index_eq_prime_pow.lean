-- Prove2me | solution 1 for GlobalTheory.UnipVol.index_eq_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:21.118218+00:00
-- url     : https://prove2.me/submissions/0f6f2037-75c2-49c9-8598-5fc24be4fd3c

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
namespace GlobalTheory.UnipVol
theorem _root_.solution {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] {p : ℕ} (hp : p.Prime)
    (hroot : ∀ (g : G) (m : ℕ), m.Coprime p → g ^ m ∈ H → g ∈ H) : ∃ k, H.index = p ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hN : ∀ (g : G) (m : ℕ), m.Coprime p → g ^ m ∈ H.normalCore → g ∈ H.normalCore := by
    intro g m hm hg
    have hg' : ∀ b : G, b * g ^ m * b⁻¹ ∈ H := hg
    show ∀ b : G, b * g * b⁻¹ ∈ H
    intro b
    refine hroot _ m hm ?_
    rw [conj_pow]
    exact hg' b
  have hfin : Finite (G ⧸ H.normalCore) := Subgroup.finite_quotient_of_finiteIndex
  have hP : IsPGroup p (G ⧸ H.normalCore) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have ho : orderOf (g : G ⧸ H.normalCore) ≠ 0 := (orderOf_pos _).ne'
    obtain ⟨s, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
    refine ⟨s, ?_⟩
    have h1 : (g ^ p ^ s) ^ m ∈ H.normalCore := by
      rw [← QuotientGroup.eq_one_iff, ← pow_mul, QuotientGroup.mk_pow, ← he]
      exact pow_orderOf_eq_one _
    have h2 := hN _ m ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm h1
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 h2
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  have h3 : H.index ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.index_dvd_of_le (Subgroup.normalCore_le H)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h3
  exact ⟨j, hj⟩
end GlobalTheory.UnipVol
