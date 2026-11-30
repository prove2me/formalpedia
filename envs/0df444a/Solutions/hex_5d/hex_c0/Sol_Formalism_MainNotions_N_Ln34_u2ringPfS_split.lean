-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u2ringPfS_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:14.632596+00:00
-- url     : https://prove2.me/submissions/fb689057-f17a-43c0-bcc2-af503445d147

import Mathlib
import Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
import Definitions.hex_02.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfSSplit
import Theorems.hex_91.hex_43.Thm_DualFramesAlt_eigenRingInvariants_card_le_of_dvd
import Theorems.hex_a8.hex_ea.Thm_DualFramesAlt_eigenRingInvariants_ev_exists
import Theorems.hex_48.hex_f6.Thm_DualFramesAlt_eigenRingInvariants_ev_inj
import Theorems.hex_fc.hex_2f.Thm_DualFramesAlt_eigenRingInvariants_mk_X
import Theorems.hex_7d.hex_88.Thm_DualFramesAlt_eigenRingInvariants_prod_dvd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9f.hex_58.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_mem_max
import Theorems.hex_f1.hex_3e.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_mk_aeval
import Theorems.hex_ea.hex_5b.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_val_unit
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_b2.hex_43.Thm_P2M_Formalism_MainNotions_N_Ln34_u2ringPfB_q__ne_zero_f6f59f0154be
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {e s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (hs : 1 ≤ s') (hes : e * s' = PD.p - 1)
    (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (c : ZMod n) (ζ : O)
    (hζ : IsPrimitiveRoot ζ PD.p) :
    ∃ (a : O) (r : Fin e → O), IsUnit a ∧ (∀ j, r j ∈ IsLocalRing.maximalIdeal O) ∧
      E c = Polynomial.C a * ∏ j, (Polynomial.X - Polynomial.C (r j)) ∧
      ∀ j, ∃ x : O, x ∈ IsLocalRing.maximalIdeal O ∧ (1 + x) ^ PD.p = 1 ∧ x ≠ 0 ∧
        (mkI x) (π' c) = (mkI x) (PowerSeries.C (r j)) := by
  have : Fact PD.p.Prime := ⟨PD.hp⟩
  obtain ⟨-, -, ⟨w, hw⟩, hdeg, ⟨w₁, hq⟩, -, -, -⟩ := hR
  set p := PD.p with hpdef
  have hp2 : 2 ≤ p := PD.hp.two_le
  set π := π' c with hπdef
  set u := (w : LetA O n) c with hudef
  have hu : IsUnit u := w.isUnit.map (Pi.evalMonoidHom (fun _ : ZMod n => PowerSeries O) c)
  have hπu : π = u * PowerSeries.X ^ s' := by rw [hπdef, hw]; rfl
  set wq := (w₁ : LetA O n) c with hwqdef
  have hwq : IsUnit wq := w₁.isUnit.map (Pi.evalMonoidHom (fun _ : ZMod n => PowerSeries O) c)
  set Ec := E c with hEcdef
  have hQ : W.q₀ = wq * Polynomial.aeval π Ec := congrFun hq c

  set I := Finset.Ico 1 p with hI
  let xs : ℕ → O := fun i => ζ ^ i - 1
  have hxroot : ∀ i, (1 + xs i) ^ p = 1 := fun i => by
    show (1 + (ζ ^ i - 1)) ^ p = 1
    rw [add_sub_cancel, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hxm : ∀ i, xs i ∈ IsLocalRing.maximalIdeal O := fun i => u2ringPfE_mem_max p hpm (hxroot i)
  have hxinj : Set.InjOn xs I := by
    intro i hi j hj hij
    have h' : ζ ^ i = ζ ^ j := sub_left_injective hij
    exact hζ.pow_inj (Finset.mem_Ico.1 hi).2 (Finset.mem_Ico.1 hj).2 h'

  have hval : ∀ i, ∃ y : O, (mkI (xs i)) π = (mkI (xs i)) (PowerSeries.C y) := fun i =>
    DualFramesAlt.eigenRingInvariants.ev_exists (hxm i) π
  choose yv hyv using hval
  have hyvm : ∀ i, yv i ∈ IsLocalRing.maximalIdeal O := by
    intro i
    obtain ⟨uv, huv⟩ := DualFramesAlt.eigenRingInvariants.ev_exists (hxm i) u
    have h1 : (mkI (xs i)) π = (mkI (xs i)) (PowerSeries.C (uv * xs i ^ s')) := by
      rw [hπu, map_mul, map_pow, huv, DualFramesAlt.eigenRingInvariants.mk_X, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    have h2 := DualFramesAlt.eigenRingInvariants.ev_inj (hxm i) ((hyv i).symm.trans h1)
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (hxm i) _ (by omega))

  have hEy : ∀ i ∈ I, Ec.eval (yv i) = 0 := by
    intro i hi
    have hxne : xs i ≠ 0 := by
      show ζ ^ i - 1 ≠ 0
      rw [sub_ne_zero]
      exact hζ.pow_ne_one_of_pos_of_lt (by have := (Finset.mem_Ico.1 hi).1; omega) (Finset.mem_Ico.1 hi).2
    obtain ⟨qv, hqv⟩ := DualFramesAlt.eigenRingInvariants.ev_exists (hxm i) W.q₀
    have h1 := congrArg (Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia (xs i))) W.q₀_def
    have e1 : (mkI (xs i)) (PowerSeries.X * W.q₀) = (mkI (xs i)) (PowerSeries.C (xs i * qv)) := by
      rw [map_mul, DualFramesAlt.eigenRingInvariants.mk_X, hqv, ← map_mul, ← map_mul]
    have e2 : (mkI (xs i)) ((1 + PowerSeries.X) ^ p - 1) =
        (mkI (xs i)) (PowerSeries.C ((1 + xs i) ^ p - 1)) := by
      simp only [map_sub, map_pow, map_add, map_one, DualFramesAlt.eigenRingInvariants.mk_X]
    rw [e1, e2, hxroot i, sub_self] at h1
    have h3 := DualFramesAlt.eigenRingInvariants.ev_inj (hxm i) h1
    have hqv0 : qv = 0 := (mul_eq_zero.1 h3).resolve_left hxne
    obtain ⟨wv, hwv⟩ := DualFramesAlt.eigenRingInvariants.ev_exists (hxm i) wq
    have hwvu : IsUnit wv := u2ringPfE_val_unit (hxm i)
      ((PowerSeries.isUnit_iff_constantCoeff).1 hwq) hwv
    have h4 : (mkI (xs i)) W.q₀ = (mkI (xs i)) (PowerSeries.C (wv * Ec.eval (yv i))) := by
      rw [hQ, map_mul, hwv, u2ringPfE_mk_aeval (hyv i), ← map_mul, ← map_mul]
    rw [hqv, hqv0] at h4
    have h5 := DualFramesAlt.eigenRingInvariants.ev_inj (hxm i) h4
    exact (mul_eq_zero.1 h5.symm).resolve_left hwvu.ne_zero

  have hfib : ∀ y ∈ IsLocalRing.maximalIdeal O, (I.filter fun i => yv i = y).card ≤ s' := by
    intro y hy
    set Fb := I.filter fun i => yv i = y with hFb
    set Tt := Fb.image xs with hTt
    have hTcard : Tt.card = Fb.card :=
      Finset.card_image_of_injOn (hxinj.mono (by intro i hi; exact (Finset.mem_filter.1 hi).1))
    have hTm : ∀ t ∈ Tt, t ∈ IsLocalRing.maximalIdeal O := by
      intro t ht; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact hxm i
    have hf0 : ∀ t ∈ Tt, Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia t) (π - PowerSeries.C y) = 0 := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      rw [map_sub, hyv i, (Finset.mem_filter.1 hi).2, sub_self]
    obtain ⟨k, hk⟩ := DualFramesAlt.eigenRingInvariants.prod_dvd Tt hTm _ hf0
    have hres : (π - PowerSeries.C y).map (IsLocalRing.residue O) =
        (PowerSeries.X ^ s' * u).map (IsLocalRing.residue O) := by
      rw [hπu, map_sub, PowerSeries.map_C, (IsLocalRing.residue_eq_zero_iff y).2 hy, map_zero, sub_zero,
        mul_comm]
    have := (DualFramesAlt.eigenRingInvariants.card_le_of_dvd Tt hTm hu hres hk).1
    omega

  set S := I.image yv with hS
  have hcardI : I.card = p - 1 := by rw [hI, Nat.card_Ico]
  have hsum := Finset.card_eq_sum_card_image yv I
  have hle : I.card ≤ S.card * s' := by
    rw [hsum]
    have := Finset.sum_le_card_nsmul S (fun y => (I.filter fun i => yv i = y).card) s'
      (fun y hy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact hfib _ (hyvm i))
    simpa using this
  have hSe : e ≤ S.card := by
    have h1 : e * s' ≤ S.card * s' := by rw [hes, ← hcardI]; exact hle
    exact Nat.le_of_mul_le_mul_right h1 (by omega)

  have hq0 : W.q₀ ≠ 0 := u2ringPfB_q₀_ne_zero W PD.hp.ne_zero
  have hEc0 : Ec ≠ 0 := by
    intro h0; apply hq0; rw [hQ, h0, map_zero, mul_zero]
  have hSroots : S ⊆ Ec.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hEc0]
    exact hEy i hi
  have hroots_le : Multiset.card Ec.roots ≤ e := (hdeg c) ▸ Polynomial.card_roots' Ec
  have h1 : S.card ≤ Ec.roots.toFinset.card := Finset.card_le_card hSroots
  have h2 : Ec.roots.toFinset.card ≤ Multiset.card Ec.roots := Multiset.toFinset_card_le _
  have hSeq : S = Ec.roots.toFinset := Finset.eq_of_subset_of_card_le hSroots (by omega)
  have hcardr : Multiset.card Ec.roots = Ec.natDegree := by rw [hdeg c]; omega
  have hnodup : Ec.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]; omega
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcardr

  set s := Ec.roots.toFinset with hsdef
  have hscard : s.card = e := by omega
  let eqv : Fin e ≃ s := (s.equivFin.trans (finCongr hscard)).symm
  refine ⟨Ec.leadingCoeff, fun j => (eqv j : O), ?_, ?_, ?_, ?_⟩
  ·
    by_contra hna
    have ham : Ec.leadingCoeff ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hna
    have hq : W.q₀ = PowerSeries.C Ec.leadingCoeff *
        (wq * Polynomial.aeval π (Ec.roots.map fun a => Polynomial.X - Polynomial.C a).prod) := by
      rw [hQ]
      conv_lhs => rw [← hsplit]
      rw [map_mul, Polynomial.aeval_C, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    have hc1 := congrArg (PowerSeries.coeff (p - 1)) hq
    rw [PowerSeries.coeff_C_mul] at hc1
    have hcoef : PowerSeries.coeff (p - 1) W.q₀ = 1 := by
      have h := congrArg (PowerSeries.coeff p) W.q₀_def
      have e : (1 + PowerSeries.X : PowerSeries O) ^ p =
          ((((1 : Polynomial O) + Polynomial.X) ^ p : Polynomial O) : PowerSeries O) := by
        simp [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
      obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [map_sub, e, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_self,
        PowerSeries.coeff_one, if_neg (by omega), sub_zero, hp', PowerSeries.coeff_succ_X_mul] at h
      rw [hp', Nat.add_sub_cancel]
      exact_mod_cast h
    rw [hcoef] at hc1
    have : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [hc1]; exact Ideal.mul_mem_right _ _ ham
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)
  · intro j
    show (eqv j : O) ∈ IsLocalRing.maximalIdeal O
    have hj : (eqv j : O) ∈ S := by rw [hSeq]; exact (eqv j).2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hj
    rw [← hi]; exact hyvm i
  · conv_lhs => rw [← hsplit]
    congr 1
    have hval : s.val = Ec.roots := by rw [hsdef, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
    rw [← hval, ← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort s]
    exact (Equiv.prod_comp eqv (fun x : s => Polynomial.X - Polynomial.C (x : O))).symm
  · intro j
    have hj : (eqv j : O) ∈ S := by rw [hSeq]; exact (eqv j).2
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 hj
    refine ⟨xs i, hxm i, hxroot i, ?_, ?_⟩
    · show ζ ^ i - 1 ≠ 0
      rw [sub_ne_zero]
      exact hζ.pow_ne_one_of_pos_of_lt (by have := (Finset.mem_Ico.1 hi).1; omega) (Finset.mem_Ico.1 hi).2
    · show (mkI xs i) π = _
      rw [hyv i]
      show _ = (mkI xs i) (PowerSeries.C (eqv j : O))
      rw [hij]
end Formalism.MainNotions.N.Ln34
