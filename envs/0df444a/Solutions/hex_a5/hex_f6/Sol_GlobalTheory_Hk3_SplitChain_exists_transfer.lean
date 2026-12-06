-- Prove2me | solution 1 for GlobalTheory.Hk3.SplitChain.exists_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:36.557175+00:00
-- url     : https://prove2.me/submissions/68f03ff4-acef-4d32-8602-59d75092992d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeterssonFormProportionalClassSumAllLevelsStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_4c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrimeStatement
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlaceStatement
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_22.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPrimeHeckeTransferCompositeLift
import Theorems.hex_9c.hex_fb.Thm_Formalism_DivisionValues_GluingInclusion_conjIdeal_eq
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_6d.hex_fe.Thm_Formalism_L2_Col_map_blockPoly
import Theorems.hex_8e.hex_84.Thm_Formalism_L2_JoinChr_locU_val
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_07.hex_a4.Thm_GlobalTheory_Hk3_SplitChain_chain_poly
import Theorems.hex_09.hex_78.Thm_GlobalTheory_Hk3_SplitChain_constants
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_Hk3_SplitChain_exists_chain
import Theorems.hex_b6.hex_40.Thm_GlobalTheory_Hk3_SplitChain_splitC_delta
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_Hk3_SplitChain_step_match
import Theorems.hex_62.hex_5f.Thm_GlobalTheory_Hk3_SplitChain_unrPl_mul_inv
import Theorems.hex_6d.hex_71.Thm_GlobalTheory_Hk3_SplitChain_unrPl_step
import Theorems.hex_d4.hex_24.Thm_GlobalTheory_Hk3_SplitChain_val_conj
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_bb.hex_86.Thm_GlobalTheory_T_matchE_of_chainStep_matches
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels
import Theorems.hex_07.hex_21.Thm_GlobalTheory_T_thetaVacuum_heckeIdentity_splitPlace
import Theorems.hex_77.hex_bc.Thm_GlobalTheory_T_theta_lift_levels_good_primes_properties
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SplitChain
open Formalism.L2.Col (heckePolyOf blockPoly gaussBin)
variable {D : D7}
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Chain.LiftInteg D → Core R F → SchurAll R → ∀ t (P : A.ok t), ∃ z : ℕ → ℕ → ℂ, (∀ k, k ≤ D.sp.X'.rank → MatchE R t (R.pl P) (Finsupp.single (splitLab D.sp.X'.rank k) 1) (splitC (Yc D 0).rank (z k))) ∧ ∀ a : ℕ → ℂ, Formalism.L2.Col.heckePolyOf D.sp.X'.rank (A.q P) (fun k => ∑ j ∈ Finset.range ((Yc D 0).rank + 1), z k j * a j) = (Formalism.L2.Col.heckePolyOf (Yc D 0).rank (A.q P) a).comp (C ((A.q P : ℂ) ^ (D.R.m / 2 * D.R.t)) * X) * ((A.fam.R t).blockProd P).map D.what₂.embLL := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hL hC hS t P
  obtain ⟨-, g2, -, g4⟩ := GlobalTheory.T.theta_lift_levels_good_primes_properties R F hC.lev
  obtain ⟨hG, hP, hq⟩ := g4 hC.fam t P P.2
  have hG' := (g2 t _ hG).2.1
  obtain ⟨u1, u2⟩ := GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t _ hG
  obtain ⟨v1, v2⟩ := GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t _ hG'
  have hm := D.R.two_le_m
  have hP' : conjPl (conjPl (R.pl P)) ≠ conjPl (R.pl P) := by rw [Formalism.DivisionValues.ValuationRepresentative.conjPl_conjPl]; exact hP.symm
  obtain ⟨e, he⟩ := GlobalTheory.MovedIdem.exists_isIdemAt (conjPl (R.pl P)) (by
    rw [Formalism.DivisionValues.GluingInclusion.conjIdeal_eq]
    exact fun h => hP' (HeightOneSpectrum.ext h))
  obtain ⟨ϖ, h1, h2⟩ : ∃ ϖ ∈ (conjPl (R.pl P)).asIdeal, ϖ ∉ (conjPl (R.pl P)).asIdeal ^ 2 :=
    SetLike.exists_of_lt (Ideal.pow_lt_self _ (conjPl (R.pl P)).ne_bot (conjPl (R.pl P)).isPrime.ne_top 2 le_rfl)
  have h0 : (ϖ : D.host.E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 fun h => h2 (h ▸ zero_mem _)
  obtain ⟨x, hx⟩ : ∃ x : (AE D)ˣ, (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e) :=
    ⟨Formalism.L2.JoinChr.locU he.1.1 (Units.mk0 _ h0), by
      rw [Formalism.L2.JoinChr.locU_val, Formalism.L2.JoinChr.locE, Units.val_mk0]; ring⟩
  have hY : ∀ j, j ≤ D.R.m → (Yc D j).rank = D.R.r + j * D.R.t := fun j hj => by
    rw [D.sp.Y_rank _ (min_le_right _ _), min_eq_left hj]; rfl
  have hX : D.sp.X'.rank = D.R.r + D.R.m * D.R.t := D.sp.X'_rank
  have hn : ∀ j, D.R.r + (j + 1) * D.R.t = D.R.r + j * D.R.t + D.R.t := fun j => by ring
  let μ := R.toLevCh.mu t
  let ν : ℕ → ℂ := fun i => (((Lift.chrStep μ R.eta (i + 1)).1 x : ℂ) * (Real.sqrt (A.q P) : ℂ) ^ (D.R.r + i * D.R.t))⁻¹
  let s : ℕ → ℂ := fun i => ν i * (((Lift.chrStep μ R.eta (i + 1)).2 x : ℂ) * (Real.sqrt (A.q P) : ℂ) ^ (D.R.r + (i + 1) * D.R.t))
  obtain ⟨W, w0, w1⟩ := exists_chain D.R.m (fun j => D.R.r + j * D.R.t)
    fun j => stepMat (A.q P) (D.R.r + j * D.R.t) D.R.t (ν j) (s j)
  have hmm : D.R.m - 1 + 1 = D.R.m := by omega
  have hfix : FixAll R t (R.pl P) := by
    refine ⟨fun k hk => ?_, ?_, fun i => ?_⟩
    · have := unrPl_step (u2 (k + 1) (by omega) hk.le) u1
      exact (GlobalTheory.T.thetaVacuum_heckeIdentity_splitPlace _ _ _ _ _ _ _ (hC.chain.ωY t k hk) hP this.1 this.2).1
    · have := unrPl_step (u2 D.R.m (by omega) le_rfl) u1
      exact (GlobalTheory.T.thetaVacuum_heckeIdentity_splitPlace _ _ _ _ _ _ _ (hC.chain.ωX t) hP this.1 this.2).1
    · have := u2 ((i : ℕ) + 1) (by omega) i.2
      exact (GlobalTheory.T.thetaVacuum_heckeIdentity_splitPlace _ _ _ _ _ _ _ (hC.thP.ωP i t) hP this (unrPl_mul_inv this u1)).1
  refine ⟨W 0, fun k hk => ?_, fun a => ?_⟩
  · rw [hY 0 (Nat.zero_le _)]
    refine GlobalTheory.T.matchE_of_chainStep_matches R F hL hC hS t _ hG hfix _ (fun j => splitC (D.R.r + j * D.R.t) (W j k)) ?_ fun j hj => ?_
    · have hW := hC.chain.ωX t
      have h3 := step_match (ν := ν (D.R.m - 1)) (s := s (D.R.m - 1)) hW hP (unrPl_step (u2 D.R.m (by omega) le_rfl) u1)
        (unrPl_step (v2 D.R.m (by omega) le_rfl) v1) he h1 h2 hx (hY _ (Nat.sub_le _ _)) hX
        (by rw [← hn, hmm]) hq (by simp only [ν, hmm, μ]) (by simp only [s, hmm, μ]) (W D.R.m k)
      rw [funext (w0 k), ← hX, splitC_delta hk] at h3
      have h4 := funext (w1 (D.R.m - 1) (by omega) k)
      simp only [hmm] at h4
      rw [funext (w0 k), ← hX] at h4
      simp only [h4]
      exact h3
    · have h3 := step_match (ν := ν j) (s := s j) (hC.chain.ωY t j hj) hP (unrPl_step (u2 (j + 1) (by omega) hj.le) u1)
        (unrPl_step (v2 (j + 1) (by omega) hj.le) v1) he h1 h2 hx (hY _ (by omega)) (hY _ hj.le)
        (hn j) hq rfl rfl (W (j + 1) k)
      simp only [funext (w1 j (by omega) k)]
      exact h3
  · have hq0 : A.q P ≠ 0 := by
      rw [hq]
      exact fun h => (R.pl P).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    obtain ⟨c1, c2⟩ := constants (A.q P) D.R.r D.R.t D.R.m hq0 (Formalism.L2.NTheta.odd_r D.R) D.R.t_odd D.R.m_even
      (fun i => (μ (i + 1) x : ℂ)) (R.eta x : ℂ) (fun i => Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
      (fun i => ((Lift.chrStep μ R.eta (i + 1)).1 x : ℂ)) (fun i => ((Lift.chrStep μ R.eta (i + 1)).2 x : ℂ)) ν s
      (fun i => by unfold Lift.chrStep; split_ifs <;> simp) (fun i => by unfold Lift.chrStep; split_ifs <;> simp)
      (fun i => rfl) (fun i => rfl)
    have h3 := chain_poly (A.q P) D.R.t D.R.m (fun j => D.R.r + j * D.R.t) hn ν s W w0 w1 D.R.m 0 (zero_add _) a
    rw [hX, hY 0 (Nat.zero_le _), h3, c1]
    congr 1
    obtain ⟨_, _, _, tie⟩ := hC.fam.tie
    obtain ⟨-, r1, r2⟩ := tie.ranks
    have hres : ∀ j, j < D.R.m → ∃ n, ResEta D (μ (j + 1)) n := by
      intro j hj
      have : (∃ n, ResEta D (Lift.chrStep μ R.eta (j + 1)).1 n) ∧ ∃ n, ResEta D (Lift.chrStep μ R.eta (j + 1)).2 n := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h | h
        · exact ⟨⟨_, (hC.chain.ωY t j h).resS⟩, _, (hC.chain.ωY t j h).resT⟩
        · rw [show j + 1 = D.R.m from h]
          exact ⟨⟨_, (hC.chain.ωX t).resS⟩, _, (hC.chain.ωX t).resT⟩
      unfold Lift.chrStep at this
      split_ifs at this
      · exact this.2
      · exact this.1
    have hval : ∀ j : Fin D.R.m, ((μ ((j : ℕ) + 1) x : Circle) : ℂ)⁻¹ = D.what₂.embLL (A.muVal j t P : D.what₂.LL) := by
      intro j
      obtain ⟨n, hn⟩ := hres j j.2
      obtain ⟨e', y, a1, a2, a3⟩ := val_conj hn (u2 ((j : ℕ) + 1) (by omega) j.2) he h1 h2 hx
      rw [← Circle.coe_inv, a3, hC.fam.muVal j t P P.2]
      have b1 := (hC.lev.mu0 j).2 _ e' a1 _ y a2
      have b2 := (hC.lev.xi t).2 _ e' a1 _ y a2
      show ((R.mu0 ((j : ℕ) + 1) y * R.xi t y : Circle) : ℂ) =
        (((R.C.mu0 j).locK (R.pl P) (Formalism.L2.Host.unif (R.pl P)) * (R.xiH t).locK (R.pl P) (Formalism.L2.Host.unif (R.pl P)) : ℂˣ) : ℂ)
      rw [Circle.coe_mul, b1, b2, Units.val_mul]
    show _ = Polynomial.map D.what₂.embLL ((List.ofFn fun j : Fin D.R.m => fun P : A.ok t =>
      Formalism.L2.Col.firstValB (fun P : Pl0 => A.muVal j t P) A.q A.r D.R.m A.t P).map fun ν => blockPoly (ν P) (A.q P) A.t).prod
    rw [List.map_ofFn, List.prod_ofFn, Polynomial.map_prod, ← Finset.range_eq_Ico, Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Formalism.L2.Col.map_blockPoly, Formalism.L2.Col.firstValB, map_mul, map_pow, map_natCast]
    rw [c2 j j.2, hval, r1, r2]
