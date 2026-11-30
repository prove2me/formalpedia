-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:33:40.657439+00:00
-- url     : https://prove2.me/submissions/7d11eb9c-20ed-4708-b204-112e91d5e897

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_1d.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_pow_letE_34eb8c495f5d
import Theorems.hex_e9.hex_43.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__E_pow___5f1ab99045e6
import Theorems.hex_2a.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_KL_toLin_pow_apply
import Theorems.hex_ce.hex_8d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL___lE_82ac736f163c
import Theorems.hex_c6.hex_a1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL_smul_eq___5d73395eb5be
import Theorems.hex_d5.hex_15.Thm_Formalism_MainNotions_UnusedSlot80_KL_prod_update
import Theorems.hex_0a.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_KL_transport
import Theorems.hex_09.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_KL_psStable_pow
import Theorems.hex_bc.hex_08.Thm_Formalism_MainNotions_UnusedSlot80_KL_cong_mul
import Theorems.hex_fb.hex_0d.Thm_Formalism_MainNotions_UnusedSlot80_KL_cong_pow
import Theorems.hex_40.hex_13.Thm_Formalism_MainNotions_UnusedSlot80_KL_cong_prod
import Theorems.hex_0f.hex_a0.Thm_Formalism_MainNotions_UnusedSlot80_KL_cong_of_eq
import Theorems.hex_81.hex_1c.Thm_Formalism_MainNotions_UnusedSlot80_KL_cancel_ps
import Theorems.hex_19.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_KL_chi_pow_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (hU : PsUnitE W) (hC : PsCoprime W) (hG : LevGrad W) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) {a : ZMod n} {ell : ℕ} {α : ℕ → ℤ} {s : ℕ} (hs : s < ell) {f : W.EE}
    (hf : InId W a ell α f) :
    ∃ κ : ℕ, InId W a ell (Function.update α s (α s + 1))
      (lE W κ * Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) (Polynomial.X ^ (PD.p ^ ell) -
        Polynomial.C (((W.χΓ W.gam) ^ (α s * (PD.p : ℤ) ^ ell) : Oˣ) : O)) f) := by
  obtain ⟨u, hu, hfu⟩ := hf
  have hfu' : ιE (denI W ell α) * f = ιE (letE a * numI W ell α * u) := hfu
  choose r hr r' hr' hrr hσ using psStable_pow W hS (PD.p ^ ell)
  have htr := transport W (W.γA W.gam ^ (PD.p ^ ell)) (W.γE W.gam ^ (PD.p ^ ell))
    (γE_pow_ι W _ _) (γA_pow_letE W _ _) r r' hrr hσ hfu'
  set c : O := (((W.χΓ W.gam) ^ (α s * (PD.p : ℤ) ^ ell) : Oˣ) : O) with hc
  set cA : LetA O n := algebraMap O (LetA O n) c
  set ρn := ∏ t ∈ Finset.range ell, r t ^ (α t).toNat
  set ρd := ∏ t ∈ Finset.range ell, r' t ^ (-(α t)).toNat
  set ΓA := W.γA W.gam ^ (PD.p ^ ell)
  have haev : Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) (Polynomial.X ^ (PD.p ^ ell) - Polynomial.C c) f =
      (W.γE W.gam ^ (PD.p ^ ell)) f - ιE cA * f := by
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, LinearMap.sub_apply, toLin_pow_apply,
      Module.algebraMap_end_apply, smul_eq_ι]
  have key : ιE (denI W ell α) * ((W.γE W.gam ^ (PD.p ^ ell)) f - ιE cA * f) =
      ιE (letE a * numI W ell α * (ρd * ρn * ΓA u - cA * u)) := by
    rw [mul_sub, htr, mul_left_comm (ιE (denI W ell α)) (ιE cA) f, hfu', ← map_mul, ← map_sub]; congr 1; ring

  have hps := ps_mem W hπ
  have hl := lA_mem W
  have hGs := hG ell s hs
  have cong_t : ∀ t, t ≠ s → Cong W s (r t) 1 ∧ Cong W s (r' t) 1 := by
    intro t hts
    obtain ⟨h1, hh1, e1⟩ := hGs.1 (ps W t) (hps t)
    rw [hσ t] at e1
    obtain ⟨κ, x, hx, y, hy, e2⟩ := hC s t (Ne.symm hts)
    have E3 : lA W ^ κ * (r t - 1) = ps W s * (x * (r t - 1) + y * h1) := by
      linear_combination (r t - 1) * e2 + y * e1
    have hS3 : x * (r t - 1) + y * h1 ∈ W.AΔ :=
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx (Subalgebra.sub_mem _ (hr t) (Subalgebra.one_mem _)))
        (Subalgebra.mul_mem _ hy hh1)
    refine ⟨⟨κ, _, hS3, E3⟩, ⟨κ, -(r' t) * (x * (r t - 1) + y * h1),
      Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (hr' t)) hS3, ?_⟩⟩
    linear_combination (-(r' t)) * E3 + lA W ^ κ * hrr t
  set χA : LetA O n := algebraMap O (LetA O n) ((chiL W ell : Oˣ) : O)
  set χiA : LetA O n := algebraMap O (LetA O n) (((chiL W ell)⁻¹ : Oˣ) : O)
  have hχ : χA * χiA = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hχm : χA ∈ W.AΔ := Subalgebra.algebraMap_mem _ _
  have hχim : χiA ∈ W.AΔ := Subalgebra.algebraMap_mem _ _
  have cong_s : Cong W s (r s) χA ∧ Cong W s (r' s) χiA := by
    obtain ⟨h2, hh2, e2⟩ := hGs.2
    rw [hσ s] at e2
    have E4 : r s - χA = ps W s * h2 :=
      cancel_ps W hU s (by linear_combination e2)
    refine ⟨⟨0, h2, hh2, by rw [pow_zero, one_mul]; exact E4⟩,
      ⟨0, -(r' s) * χiA * h2, Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (hr' s)) hχim) hh2, ?_⟩⟩
    rw [pow_zero, one_mul]
    linear_combination (-(r' s) * χiA) * E4 + χiA * hrr s - r' s * hχ
  have hms : s ∈ Finset.range ell := Finset.mem_range.2 hs
  have congN : Cong W s ρn (χA ^ (α s).toNat) := by
    have h0 : Cong W s (∏ t ∈ (Finset.range ell).erase s, r t ^ (α t).toNat)
        (∏ t ∈ (Finset.range ell).erase s, (1 : LetA O n) ^ (α t).toNat) :=
      cong_prod W _ _ _ (fun t => Subalgebra.pow_mem _ (hr t) _) (fun t => Subalgebra.pow_mem _ (Subalgebra.one_mem _) _)
        fun t ht => cong_pow W (hr t) (Subalgebra.one_mem _) (cong_t t (Finset.ne_of_mem_erase ht)).1 _
    have := cong_mul W (Subalgebra.pow_mem _ (hr s) _) (Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (Subalgebra.one_mem _) _)
      (cong_pow W (hr s) hχm cong_s.1 (α s).toNat) h0
    have e := Finset.mul_prod_erase (Finset.range ell) (fun t => r t ^ (α t).toNat) hms
    rw [e] at this
    exact cong_of_eq W this (by simp)
  have congD : Cong W s ρd (χiA ^ (-(α s)).toNat) := by
    have h0 : Cong W s (∏ t ∈ (Finset.range ell).erase s, r' t ^ (-(α t)).toNat)
        (∏ t ∈ (Finset.range ell).erase s, (1 : LetA O n) ^ (-(α t)).toNat) :=
      cong_prod W _ _ _ (fun t => Subalgebra.pow_mem _ (hr' t) _) (fun t => Subalgebra.pow_mem _ (Subalgebra.one_mem _) _)
        fun t ht => cong_pow W (hr' t) (Subalgebra.one_mem _) (cong_t t (Finset.ne_of_mem_erase ht)).2 _
    have := cong_mul W (Subalgebra.pow_mem _ (hr' s) _) (Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (Subalgebra.one_mem _) _)
      (cong_pow W (hr' s) hχim cong_s.2 (-(α s)).toNat) h0
    have e := Finset.mul_prod_erase (Finset.range ell) (fun t => r' t ^ (-(α t)).toNat) hms
    rw [e] at this
    exact cong_of_eq W this (by simp)
  have hρn : ρn ∈ W.AΔ := Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr t) _
  have hρd : ρd ∈ W.AΔ := Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr' t) _
  have congU : Cong W s (ΓA u) u := by
    obtain ⟨h, hh, e⟩ := hGs.1 u hu
    exact ⟨0, h, hh, by rw [pow_zero, one_mul]; exact e⟩
  have congAll : Cong W s (ρd * ρn * ΓA u) (cA * u) := by
    have h1 := cong_mul W hρd (Subalgebra.pow_mem _ hχm _) congD congN
    have h2 := cong_mul W (Subalgebra.mul_mem _ hρd hρn) hu h1 congU
    refine cong_of_eq W h2 ?_
    have : χiA ^ (-(α s)).toNat * χA ^ (α s).toNat = cA := by
      simp only [χiA, χA, cA, hc, ← map_pow, ← map_mul]
      rw [chi_pow_eq]
    rw [this]
  obtain ⟨κ, h, hh, eh⟩ := congAll
  refine ⟨κ, ?_⟩
  rw [haev]
  obtain ⟨R, hR1, hR2⟩ := prod_update (ps W) (fun z : ℤ => z.toNat) ell α hs (α s + 1)
  obtain ⟨R', hR1', hR2'⟩ := prod_update (ps W) (fun z : ℤ => (-z).toNat) ell α hs (α s + 1)
  rcases le_or_gt 0 (α s) with hpos | hneg
  ·
    have t1 : (α s + 1).toNat = (α s).toNat + 1 := by omega
    have t2 : (-(α s + 1)).toNat = 0 := by omega
    have t3 : (-(α s)).toNat = 0 := by omega
    refine ⟨h, hh, ?_⟩
    show ιE (denI W ell (Function.update α s (α s + 1))) * (lE W κ * ((W.γE W.gam ^ (PD.p ^ ell)) f - ιE cA * f)) =
      ιE (letE a * numI W ell (Function.update α s (α s + 1)) * h)
    have hnum : numI W ell (Function.update α s (α s + 1)) = numI W ell α * ps W s := by
      simp only [numI]; rw [hR1, hR2, t1, pow_succ]; ring
    have hden : denI W ell (Function.update α s (α s + 1)) = denI W ell α := by
      simp only [denI]; rw [hR1', hR2', t2, t3]
    rw [hnum, hden, ← ι_lE, mul_left_comm, key, ← map_mul]
    congr 1
    linear_combination (letE a * numI W ell α) * eh
  ·
    have t1 : (α s + 1).toNat = 0 := by omega
    have t0 : (α s).toNat = 0 := by omega
    have t2 : (-(α s)).toNat = (-(α s + 1)).toNat + 1 := by omega
    refine ⟨h, hh, ?_⟩
    show ιE (denI W ell (Function.update α s (α s + 1))) * (lE W κ * ((W.γE W.gam ^ (PD.p ^ ell)) f - ιE cA * f)) =
      ιE (letE a * numI W ell (Function.update α s (α s + 1)) * h)
    have hnum : numI W ell (Function.update α s (α s + 1)) = numI W ell α := by
      simp only [numI]; rw [hR1, hR2, t1, t0]
    have hden : denI W ell α = ps W s * denI W ell (Function.update α s (α s + 1)) := by
      simp only [denI]; rw [hR1', hR2', t2, pow_succ]; ring
    rw [hnum]
    apply (hU s).mul_left_cancel
    rw [← mul_assoc, ← map_mul, ← hden, ← ι_lE, mul_left_comm, key]
    simp only [← map_mul]
    congr 1
    linear_combination (letE a * numI W ell α) * eh
end Formalism.MainNotions.UnusedSlot80.KL
