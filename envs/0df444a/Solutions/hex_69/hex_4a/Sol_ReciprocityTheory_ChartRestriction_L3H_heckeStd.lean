-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L3H.heckeStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:23:03.778561+00:00
-- url     : https://prove2.me/submissions/466233e7-b17c-4248-a36d-6ffd2ff8ac3c

import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Definitions.hex_c8.hex_b2.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_InvMemRl
import Theorems.hex_79.hex_a9.Thm_CompanionTheory_L3H_inv_mem_Rl
import Theorems.hex_21.hex_d7.Thm_CompanionTheory_L3H_eig_int
import Theorems.hex_c3.hex_85.Thm_CompanionTheory_HeckeA_exists_sum
import Theorems.hex_e2.hex_e8.Thm_CompanionTheory_HeckeA_op_comm_same
import Theorems.hex_91.hex_3e.Thm_CompanionTheory_L3H_comm_KL
import Theorems.hex_5e.hex_27.Thm_CompanionTheory_L3H_dosetInd_mem
import Theorems.hex_de.hex_58.Thm_CompanionTheory_L3H_heckeD_eq
import Theorems.hex_53.hex_c4.Thm_CompanionTheory_L3H_inv_of_mem
import Theorems.hex_03.hex_82.Thm_CompanionTheory_L3H_op_mem
import Theorems.hex_46.hex_c9.Thm_CompanionTheory_L3H_tSet_iff
import Theorems.hex_4d.hex_b9.Thm_CompanionTheory_L3H_tSet_same
import Theorems.hex_2e.hex_54.Thm_CompanionTheory_Split_commute_of_ne
import Theorems.hex_68.hex_d4.Thm_CompanionTheory_Split_emb_triv
import Theorems.hex_0d.hex_59.Thm_CompanionTheory_Split_exists_prime
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_0a.hex_2e.Thm_Formalism_UG_Final_HeckeCommGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.UG Formalism.L2 CompanionTheory.Split CompanionTheory.HeckeA
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L3H
open CompanionTheory.L3H
namespace ReciprocityTheory.ChartRestriction.L3H
theorem _root_.solution : HeckeStdStatement := by
  intro L _ _ _ n W _ _ ρ alg J χ B hN hB s ϖ k hs hu hk1 hk2
  have hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ) := hu
  have h0 : ϖ ≠ 0 := fun e => by simp [e] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hex : ∃ ϖ : s.v.adicCompletion (maximalRealSubfield L), Valued.v ϖ = WithZero.exp (-1 : ℤ) := ⟨ϖ, hϖ⟩
  set d := dg n s h0 k
  have hT : ∀ {f : Formalism.AUTREP.GAf L n → W}, f ∈ NG.TypeSp ρ J χ →
      tN J s ϖ k f = ((s.q : ℂ) ^ (k * (n - 1)))⁻¹ • op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f := fun {f} hf => by
    show ((s.q : ℂ) ^ (k * (n - 1)))⁻¹ • NG.heckeD J (Formalism.AUTREP.tSet L n s ϖ k) f = _
    rw [heckeD_eq hB hs (inv_of_mem hB hs hf) d (tSet_iff s h0 k)]
  have hmem : ∀ {f : Formalism.AUTREP.GAf L n → W}, f ∈ NG.TypeSp ρ J χ → tN J s ϖ k f ∈ NG.TypeSp ρ J χ := fun hf => by
    rw [hT hf]
    exact Submodule.smul_mem _ _ (op_mem hB hs hex hN hf d)
  obtain ⟨S, hS⟩ := CompanionTheory.HeckeA.exists_sum (W := W) (emb s n) (comm_KL s) (dosetInd_mem s d)
  refine ⟨fun f hf => hmem hf, fun f hf f' hf' c => ?_, fun s' ϖ' k' hs' hu' hk1' hk2' f hf => ?_, fun f hf hf0 μ hμ l hl hsl => ?_⟩
  · rw [hT (Submodule.add_mem _ (Submodule.smul_mem _ c hf) hf'), hT hf, hT hf']
    funext g
    simp only [hS, Pi.add_apply, Pi.smul_apply, Finset.smul_sum, Finset.sum_add_distrib, smul_add, smul_comm c]
  · have hϖ' : Valued.v ϖ' = WithZero.exp (-1 : ℤ) := hu'
    have h0' : ϖ' ≠ 0 := fun e => by simp [e] at hϖ'; exact WithZero.exp_ne_zero hϖ'.symm
    have hex' : ∃ ϖ : s'.v.adicCompletion (maximalRealSubfield L), Valued.v ϖ = WithZero.exp (-1 : ℤ) := ⟨ϖ', hϖ'⟩
    set d' := dg n s' h0' k'
    have hT' : ∀ {f : Formalism.AUTREP.GAf L n → W}, f ∈ NG.TypeSp ρ J χ →
        tN J s' ϖ' k' f = ((s'.q : ℂ) ^ (k' * (n - 1)))⁻¹ • op (emb s' n) (KL s' n) (dosetInd ℂ (KL s' n) d') f :=
      fun {f} hf => by
        show ((s'.q : ℂ) ^ (k' * (n - 1)))⁻¹ • NG.heckeD J (Formalism.AUTREP.tSet L n s' ϖ' k') f = _
        rw [heckeD_eq hB hs' (inv_of_mem hB hs' hf) d' (tSet_iff s' h0' k')]
    have hmem' : ∀ {f : Formalism.AUTREP.GAf L n → W}, f ∈ NG.TypeSp ρ J χ → tN J s' ϖ' k' f ∈ NG.TypeSp ρ J χ := fun hf => by
      rw [hT' hf]
      exact Submodule.smul_mem _ _ (op_mem hB hs' hex' hN hf d')
    obtain ⟨S', hS'⟩ := CompanionTheory.HeckeA.exists_sum (W := W) (emb s' n) (comm_KL s') (dosetInd_mem s' d')
    have sm : ∀ (c : ℂ) (f : Formalism.AUTREP.GAf L n → W),
        op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) (c • f) = c • op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f :=
      fun c f => funext fun g => by simp only [hS, Pi.smul_apply, Finset.smul_sum, smul_comm c]
    have sm' : ∀ (c : ℂ) (f : Formalism.AUTREP.GAf L n → W),
        op (emb s' n) (KL s' n) (dosetInd ℂ (KL s' n) d') (c • f) = c • op (emb s' n) (KL s' n) (dosetInd ℂ (KL s' n) d') f :=
      fun c f => funext fun g => by simp only [hS', Pi.smul_apply, Finset.smul_sum, smul_comm c]
    rw [hT (hmem' hf), hT' hf, hT' (hmem hf), hT hf, sm, sm', smul_comm ((s.q : ℂ) ^ (k * (n - 1)))⁻¹]
    congr 1
    congr 1
    by_cases hv : s'.v = s.v
    · obtain ⟨d'', hd''⟩ := tSet_same s s' hv h0' k'
      have e' : ∀ {f : Formalism.AUTREP.GAf L n → W}, CompanionTheory.HeckeA.Inv (emb s' n) (KL s' n) f →
          CompanionTheory.HeckeA.Inv (emb s n) (KL s n) f →
          op (emb s' n) (KL s' n) (dosetInd ℂ (KL s' n) d') f = op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d'') f :=
        fun {f} h1 h2 => by rw [← heckeD_eq hB hs' h1 d' (tSet_iff s' h0' k'), heckeD_eq hB hs h2 d'' hd'']
      have hc := Formalism.UG.Final.HeckeCommGL (maximalRealSubfield L) s.v n ℂ _ (dosetInd_mem s d) _ (dosetInd_mem s d'')
      have hop : op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f ∈ NG.TypeSp ρ J χ := op_mem hB hs hex hN hf d
      rw [e' (inv_of_mem hB hs' hf) (inv_of_mem hB hs hf), e' (inv_of_mem hB hs' hop) (inv_of_mem hB hs hop)]
      exact CompanionTheory.HeckeA.op_comm_same (emb s n) (comm_KL s) (dosetInd_mem s d) (dosetInd_mem s d'') hc
        (inv_of_mem hB hs hf)
    · funext g
      simp only [hS, hS', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm, mul_assoc, mul_assoc, commute_of_ne hv (emb_triv s' _) (emb_triv s _)]
  ·
    haveI : Fact l.Prime := ⟨hl⟩
    obtain ⟨p, hp, hA, fq, hfq⟩ := exists_prime s
    have hlp : ¬ l ∣ s.q ^ (k * (n - 1)) := fun h => hsl (by
      rw [hfq, ← pow_mul] at h
      exact ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h)) ▸ hA)
    have hq0 : ((s.q : ℂ) ^ (k * (n - 1))) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by rw [hfq]; exact pow_ne_zero _ hp.ne_zero))
    have hop : op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f = ((s.q : ℂ) ^ (k * (n - 1)) * μ) • f := by
      rw [← smul_smul, ← hμ, hT hf, smul_smul, mul_inv_cancel₀ hq0, one_smul]
    have hν := eig_int alg hB hs hsl d hf hf0 _ hop
    obtain ⟨r, hr⟩ := inv_mem_Rl (l := l) (m := s.q ^ (k * (n - 1))) hlp
    have hμR : IsIntegral (Rl l) μ := by
      have := (isIntegral_algebraMap (x := r)).mul hν
      rwa [hr, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul] at this
    haveI : IsScalarTower ℤ (Rl l) ℂ := IsScalarTower.of_algebraMap_eq fun _ => by simp
    obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Ideal.span {(l : ℤ)}).primeCompl μ hμR
    have hm' : ¬ l ∣ m.natAbs := fun h => hm (Ideal.mem_span_singleton.2 (Int.natCast_dvd.2 h))
    refine ⟨m.natAbs, hm', ?_⟩
    have e1 : (m • μ : ℂ) = (m : ℂ) * μ := zsmul_eq_mul μ m
    rw [Submonoid.mk_smul, e1] at hmi
    rcases Int.natAbs_eq m with h | h
    · rwa [h, Int.cast_natCast] at hmi
    · have := hmi.neg
      rwa [h, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg] at this
end ReciprocityTheory.ChartRestriction.L3H
