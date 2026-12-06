-- Prove2me | solution 1 for GlobalTheory.Cyc.InvKilled.invariants_killed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:41.454644+00:00
-- url     : https://prove2.me/submissions/a1768abb-c7d6-4c9c-9dee-5537383caa44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLatticeStatement
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_53.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemOL
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsVanishAtPrimeOfAdmissible
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_Cyc_InvKilled_killed_of_coord
import Theorems.hex_80.hex_5c.Thm_GlobalTheory_Cyc_InvKilled_killed_quot
import Theorems.hex_b1.hex_c6.Thm_GlobalTheory_T_exists_continuous_galoisLatticeMatrix_integral
import Theorems.hex_90.hex_2f.Thm_GlobalTheory_T_exists_tau_component_frame_of_lattice
import Theorems.hex_c7.hex_96.Thm_GlobalTheory_T_prime_pow_smul_mem_of_twistedInvariant_mod_lattice
import Theorems.hex_3f.hex_bc.Thm_P2M_GlobalTheory_Cyc_InvKilled_Ks_mono__7b85c9f74f42
import Theorems.hex_35.hex_ff.Thm_P2M_GlobalTheory_Cyc_InvKilled_act_algebraMap__e7e91aae00a6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvKilled
variable {l : ℕ} [Fact l.Prime]
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; H0at S E := by
  intro D HW F h7 l _ K s LL h S E M0 h0 T τ hW hj x hx
  have hell : ell S = l := (D.loc l).PD_p K
  have hs : S.W.s = s := (HW l).W_s K s LL h
  obtain ⟨d, M, A, hM⟩ := (GlobalTheory.T.exists_continuous_galoisLatticeMatrix_integral l K LL T).1
  obtain ⟨r, P, U, g, J, hJ, hfin, hFr, hHT, hPM, hb1, hb2, hint⟩ :=
    GlobalTheory.T.exists_tau_component_frame_of_lattice D HW F h7 l K s LL h T M0 h0 τ hW d M A hM
  have hact : IsActC (D.locA l).actC := ⟨(D.locA l).actC_ext, (D.locA l).actC_norm⟩
  have hχ : IsCyc (D.loc l).χQ := (D.loc l).χQ_cyc
  set m := mN l s (M0 + h0) with hm
  have hsm : s + 1 ≤ m := by rw [hm, mN]; omega
  have hs1 := h.1
  have hLev : Lev l m := ⟨by omega, fun _ => by omega⟩
  have hG : Gj K m ≤ GK K :=
    IntermediateField.fixingSubgroup_le (h.2.2.1.trans (Ks_mono' K (by omega)))
  have h0J : (0 : ℤ) ∉ J := fun hh => hj (hJ 0 hh)
  have hc0 : c0 S T τ M0 h0 = 2 + ∑ u ∈ hfin.toFinset, (m + padicValInt l u) := by
    rw [c0, hell, hs]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum (fun u => m + vZ l u) hfin
  rw [hell]
  refine killed_quot T l _ (killed_of_coord K LL T M A hM _ ?_) x hx
  intro y hy
  have hl1 : ‖(l : ℚ_[l])‖ ≤ 1 := (Padic.norm_p_lt_one).le
  rcases J.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · obtain ⟨e, u, -, hu, -⟩ := hHT
    have : IsEmpty (Fin r) := ⟨fun k => by simpa using hu k⟩
    intro a
    have := hint y ⟨0, fun a => by simp, Subsingleton.elim _ _⟩ a
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hl1) (norm_nonneg _) this
  · have key := GlobalTheory.T.prime_pow_smul_mem_of_twistedInvariant_mod_lattice l _ _ hact hχ K m r hLev U g hFr J hHT 0 h0J (imBall P) hb1
      (by rintro _ ⟨z, hz, rfl⟩; exact hb2 z hz)
      (P.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a))) (by
        intro σ hσ
        refine ⟨_, hy σ (hG hσ), ?_⟩
        have e1 : (fun a => (D.locA l).actC σ
            (P.mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) a)) =
            (P.map ((D.locA l).actC σ)).mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) := by
          funext a
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
            act_algebraMap' hact]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPM σ hσ, twAct, e1, Matrix.mulVec_mulVec]
        simp [chiC])
    rw [Finset.erase_eq_of_notMem h0J] at key
    simp only [sub_zero] at key
    have hle1 : 1 ≤ ∑ u ∈ J, (m + padicValInt l u) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun u => m + padicValInt l u)
        (fun _ _ => Nat.zero_le _) hu0)
    have hle2 : ∑ u ∈ J, (m + padicValInt l u) ≤ ∑ u ∈ hfin.toFinset, (m + padicValInt l u) :=
      Finset.sum_le_sum_of_subset fun u hu => hfin.mem_toFinset.2 (hJ u hu)
    rw [max_eq_right hle1] at key
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle2
    have hi := hint (fun a => (l : ℚ_[l]) ^ (2 + ∑ u ∈ J, (m + padicValInt l u)) * y a) (by
      have e : (fun a => algebraMap ℚ_[l] (PadicComplex l)
          ((l : ℚ_[l]) ^ (2 + ∑ u ∈ J, (m + padicValInt l u)) * y a)) =
          (l : PadicComplex l) ^ (2 + ∑ u ∈ J, (m + padicValInt l u)) •
            (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) := by
        funext a
        simp only [map_mul, map_pow, map_natCast, Pi.smul_apply, smul_eq_mul]
      rw [e, Matrix.mulVec_smul]
      exact key)
    intro a
    rw [hc0, hk, ← add_assoc, add_comm _ k, pow_add, mul_assoc, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hl1) (norm_nonneg _) (hi a)
