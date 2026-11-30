-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.fundamental_ideal_frobenius_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:23:32.700072+00:00
-- url     : https://prove2.me/submissions/89ffd1a5-2b3a-42b4-9b63-f5f148293376

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_cc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacter
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_36.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProduct
import Theorems.hex_0b.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_mem_x_ideal_iff
import Theorems.hex_d6.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_v_le_of_mem
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_v_eq_of_span
import Theorems.hex_9f.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_sq_bound
import Theorems.hex_dc.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_pow_mem_sq
import Theorems.hex_58.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_sq_le
import Theorems.hex_a5.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_eig_fun
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_digits
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_hasLen_quot
import Theorems.hex_c8.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_main
import Theorems.hex_53.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_GR_eig_rank_one
import Theorems.hex_99.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_GR_frobeniusChain_carry
import Theorems.hex_39.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_GR_r_decomp_relay
import Theorems.hex_60.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_fundamental_ideal_frobenius_powers
import Theorems.hex_fb.hex_0f.Thm_GlobalTheory_T_fundamental_ideal_frobenius_powers
import Theorems.hex_96.hex_95.Thm_PositivityTheory_HtPt_Rb_exists_inv_card
import Theorems.hex_ae.hex_f2.Thm_PositivityTheory_HtPt_Rb_f_ne_zero
import Theorems.hex_fd.hex_1f.Thm_PositivityTheory_HtPt_Rb_projL_apply
import Theorems.hex_f0.hex_bd.Thm_PositivityTheory_HtPt_Rb_proj_eigen_ne
import Theorems.hex_d4.hex_5e.Thm_PositivityTheory_HtPt_Rb_proj_eigen_self
import Theorems.hex_71.hex_8f.Thm_UpperTheory_Reformulated_B_AddCharacterCount_main
import Theorems.hex_39.hex_2d.Thm_UpperTheory_Reformulated_B_Yde4_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory.CompanionTheory.Ar.GR.ROm PositivityTheory.HtPt.Rb
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (AA : HopfOrder (C := C) R F), FStable F AA.carrier → ∀ σ : MulChar F R, IsFund p σ → ∀ c : ℕ → R, (∀ n, xIdeal AA.carrier (σ ^ p ^ n) = Ideal.span {c n}) → ∀ n, (∀ r : R, (fun a => algebraMap R C (r * (σ ^ p ^ (n + 1)) a)) ∈ sqIdeal (augIdeal AA.carrier) ↔ r ∈ Ideal.span {c n ^ p}) ∧ (∃ δ : R, c n ^ p = δ * c (n + 1)) ∧ ∀ δ : R, c n ^ p = δ * c (n + 1) → HasLen v R (OmType AA.carrier (σ ^ p ^ (n + 1))) (v (algebraMap R C δ)) := by
  intro p hpp C _ _ _ v R _ _ hv hp F _ _ _ _ f hf AA hst σ hσ c hc n
  haveI : IsDomain R := hv.hom_inj.isDomain
  have hp2 : 2 ≤ p := hpp.out.two_le
  have hf0 : 0 < f := Nat.pos_of_ne_zero (f_ne_zero hf)
  have hord : orderOf σ = p ^ f - 1 := (FundGen.main p C v R hv hp F f hf σ hσ).1
  obtain ⟨h0, -⟩ := exists_inv_card hv hp hf
  have hprin := eig_rank_one p C v R hv hp F f hf AA hst
  have hmono := (GlobalTheory.T.fundamental_ideal_frobenius_powers p C v R hv hp F f hf AA hst σ hσ c hc).2
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ (by omega)
  have hsq : ∀ n, (fun a => algebraMap R C (c n ^ p * (σ ^ p ^ (n + 1)) a)) ∈
      sqIdeal (augIdeal AA.carrier) := fun n => by
    have := pow_mem_sq AA (σ ^ p ^ n) (hc n ▸ Ideal.mem_span_singleton_self (c n)) hp2
    rwa [← pow_mul, ← pow_succ] at this
  have hdvd : ∀ n, c n ^ p ∈ Ideal.span {c (n + 1)} := fun n => by
    rw [← hc, mem_x_ideal_iff]
    exact sq_le AA (hsq n)
  have hper : ∀ n, σ ^ p ^ (n + f) = σ ^ p ^ n := fun n => by
    rw [pow_eq_pow_iff_modEq, hord, pow_add]
    have : p ^ f ≡ 1 [MOD (p ^ f - 1)] := ((Nat.modEq_iff_dvd' hq).2 dvd_rfl).symm
    simpa using this.mul_left (p ^ n)
  have hcarry := frobeniusChain_carry p f hp2 hf0 (fun n => v (algebraMap R C (c n)))
    (fun n => v_eq_of_span hv (by rw [← hc, ← hc, hper])) (fun n => hv.map_le_one _)
    (fun n => by simpa only [map_pow] using v_le_of_mem hv (hdvd n))
  choose c' hc'0 hc' using fun m : ℕ => (hprin (σ ^ m)).1
  have hdec := (r_decomp_relay p C v R hv hp F f hf AA hst σ hσ c' hc').1
  have hiff : ∀ r : R, (fun a => algebraMap R C (r * (σ ^ p ^ (n + 1)) a)) ∈
      sqIdeal (augIdeal AA.carrier) ↔ r ∈ Ideal.span {c n ^ p} := by
    intro r
    constructor
    · intro hr
      rw [hdec] at hr
      have := sq_bound hv _ ((LinearMap.proj (R := R) (φ := fun _ : F => C) 1).comp
        (projL (σ ^ p ^ (n + 1)))) (v (algebraMap R C (c n)) ^ p) ?_ _ hr
      · rw [LinearMap.comp_apply, projL_apply, proj_eigen_self h0 _ _ (eig_fun _ r)] at this
        simp only [LinearMap.proj_apply, map_one, mul_one] at this
        rw [Ideal.mem_span_singleton]
        refine hv.dvd_of_le ?_
        simpa only [map_pow] using this
      · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
        simp only [Finset.coe_Icc, Set.mem_Icc] at hm hm'
        have e : ((fun a : F => algebraMap R C (c' m * (σ ^ m) a)) *
            fun a : F => algebraMap R C (c' m' * (σ ^ m') a)) =
            fun a : F => algebraMap R C ((c' m * c' m') * (σ ^ (m + m')) a) := by
          funext a
          simp only [Pi.mul_apply, pow_add, MulChar.mul_apply, map_mul]; ring
        rw [LinearMap.comp_apply, projL_apply]
        simp only []
        rw [e]
        by_cases hχ : σ ^ p ^ (n + 1) = σ ^ (m + m')
        · rw [hχ, proj_eigen_self h0 _ _ (eig_fun _ _)]
          simp only [LinearMap.proj_apply, map_one, mul_one]
          obtain ⟨d, ⟨i, hi⟩, hd⟩ := digits (p := p) (f := f) hm.1 (by omega)
          obtain ⟨d', ⟨i', hi'⟩, hd'⟩ := digits (p := p) (f := f) hm'.1 (by omega)
          have e1 := hmono d ⟨i, hi⟩
          have e2 := hmono d' ⟨i', hi'⟩
          rw [hd, hc'] at e1
          rw [hd', hc'] at e2
          rw [map_mul, map_mul, v_eq_of_span hv e1, v_eq_of_span hv e2]
          have := hcarry (fun k => (d k : ℕ) + d' k) n ?_ ?_
          · simpa only [pow_add, Finset.prod_mul_distrib, map_prod, map_pow] using this
          · rw [Finset.sum_add_distrib]
            have a1 := Finset.single_le_sum (f := fun k => (d k : ℕ)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
            have a2 := Finset.single_le_sum (f := fun k => (d' k : ℕ)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i')
            omega
          · simp only [add_mul, Finset.sum_add_distrib, hd, hd']
            rw [← hord, ← pow_eq_pow_iff_modEq, hχ]
        · rw [proj_eigen_ne hχ _ (eig_fun _ _)]
          simp
    · intro hr
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      convert Submodule.smul_mem _ s (hsq n) using 1
      funext a
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul, mul_assoc]
  refine ⟨hiff, ?_, fun δ hδ => ?_⟩
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (hdvd n)
    exact ⟨s, hs.symm⟩
  · have hne : c (n + 1) ≠ 0 := by
      intro h
      have := hc (n + 1)
      rw [hc', h, Ideal.span_singleton_zero, Ideal.span_singleton_eq_bot] at this
      exact hc'0 _ this
    have hg : (fun a => algebraMap R C (c (n + 1) * (σ ^ p ^ (n + 1)) a)) ∈
        eig AA.carrier (σ ^ p ^ (n + 1)) :=
      ((hprin _).2 _).2 ⟨_, hc (n + 1) ▸ Ideal.mem_span_singleton_self _, rfl⟩
    have hsm : ∀ r : R, r • (fun a => algebraMap R C (c (n + 1) * (σ ^ p ^ (n + 1)) a)) =
        fun a => algebraMap R C (r * c (n + 1) * (σ ^ p ^ (n + 1)) a) := fun r => by
      funext a
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul, mul_assoc]
    refine hasLen_quot v ((Submodule.mkQ _).comp (LinearMap.toSpanSingleton R _ ⟨_, hg⟩)) ?_ δ ?_
    · refine (Submodule.mkQ_surjective _).comp ?_
      rintro ⟨g, hg'⟩
      obtain ⟨r, hr, rfl⟩ := ((hprin _).2 _).1 hg'
      rw [hc] at hr
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      exact ⟨s, Subtype.ext (hsm s)⟩
    · ext r
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change r • (fun a => algebraMap R C (c (n + 1) * (σ ^ p ^ (n + 1)) a)) ∈ _ ↔ _
      rw [hsm, hiff, hδ, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
        mul_dvd_mul_iff_right hne]
end _root_.GlobalTheory.CompanionTheory.Relay
