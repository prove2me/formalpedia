-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restTwoSums_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:47.61012+00:00
-- url     : https://prove2.me/submissions/ead228ee-f995-4aa7-b3cc-a459acb9c4f1

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Theorems.hex_af.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_triple_sum_comm
import Theorems.hex_e4.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_sSer_int
import Theorems.hex_61.hex_67.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_sumR
import Theorems.hex_e7.hex_49.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_par_add
import Theorems.hex_d7.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_par_sub
import Theorems.hex_89.hex_f7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_par_one
import Theorems.hex_b1.hex_74.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZ_inl
import Theorems.hex_3d.hex_f7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZ_inr
import Theorems.hex_12.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_dual_K
import Theorems.hex_6d.hex_eb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Aw_posAdd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_b2.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Aw_mem
import Theorems.hex_d0.hex_56.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_claimM
import Theorems.hex_04.hex_1b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_frob_lin
import Theorems.hex_26.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_odd_posAdd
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
private theorem intR_C_of_mem {ι F : Type} [Field F] (R : Subring F) {c : F} (hc : c ∈ R) :
    IntR R (MvPowerSeries.C c : MvPowerSeries ι F) := by
  classical
  intro n
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem
private theorem intR_add' {ι F : Type} [Field F] (R : Subring F) {f g : MvPowerSeries ι F}
    (hf : IntR R f) (hg : IntR R g) : IntR R (f + g) := by
  intro n
  rw [map_add]
  exact R.add_mem (hf n) (hg n)
private theorem intR_mul' {ι F : Type} [Field F] (R : Subring F) {f g : MvPowerSeries ι F}
    (hf : IntR R f) (hg : IntR R g) : IntR R (f * g) := by
  classical
  intro n
  rw [MvPowerSeries.coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (hf _) (hg _)
private theorem intR_pow {ι F : Type} [Field F] (R : Subring F) {f : MvPowerSeries ι F}
    (hf : IntR R f) (k : ℕ) : IntR R (f ^ k) := by
  induction k with
  | zero =>
    classical
    intro n
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ k ih =>
    rw [pow_succ]
    exact intR_mul' R ih hf
private theorem intR_sum' {ι F α : Type} [Field F] (R : Subring F) (s : Finset α)
    (f : α → MvPowerSeries ι F) (h : ∀ i ∈ s, IntR R (f i)) : IntR R (∑ i ∈ s, f i) := by
  intro n
  rw [map_sum]
  exact R.sum_mem fun i hi => h i hi n
private theorem cg_of_eq' {ι F : Type} [Field F] (R : Subring F) (pp : F)
    {f g : MvPowerSeries ι F} (h : f = g) : Cg R pp f g :=
  ⟨0, fun n => by rw [map_zero]; exact R.zero_mem, by rw [h, mul_zero, add_zero]⟩
private theorem cg_sub_multiset_valuation {ι F : Type} [Field F] (R : Subring F) (pp : F)
    {f g f' g' : MvPowerSeries ι F} (h : Cg R pp f g) (h' : Cg R pp f' g') :
    Cg R pp (f - f') (g - g') := by
  obtain ⟨Y, hY, rfl⟩ := h
  obtain ⟨Y', hY', rfl⟩ := h'
  refine ⟨Y - Y', fun n => ?_, by ring⟩
  rw [map_sub]
  exact R.sub_mem (hY n) (hY' n)
private theorem cg_trans' {ι F : Type} [Field F] (R : Subring F) (pp : F)
    {f g k : MvPowerSeries ι F} (h : Cg R pp f g) (h' : Cg R pp g k) : Cg R pp f k := by
  obtain ⟨Y, hY, rfl⟩ := h
  obtain ⟨Y', hY', rfl⟩ := h'
  exact ⟨Y' + Y, intR_add' R hY' hY, by ring⟩
private theorem cg_mul' {ι F : Type} [Field F] (R : Subring F) (pp : F) (hpp : pp ∈ R)
    {f g f' g' : MvPowerSeries ι F} (h : Cg R pp f g) (h' : Cg R pp f' g')
    (hg : IntR R g) (hf' : IntR R f') : Cg R pp (f * f') (g * g') := by
  obtain ⟨Y, hY, rfl⟩ := h
  obtain ⟨Y', hY', rfl⟩ := h'
  exact ⟨g * Y' + Y * (g' + MvPowerSeries.C pp * Y'),
    intR_add' R (intR_mul' R hg hY') (intR_mul' R hY hf'), by ring⟩
private theorem cg_pow' {ι F : Type} [Field F] (R : Subring F) (pp : F) (hpp : pp ∈ R)
    {f g : MvPowerSeries ι F} (h : Cg R pp f g) (hf : IntR R f) (hg : IntR R g) (k : ℕ) :
    Cg R pp (f ^ k) (g ^ k) := by
  induction k with
  | zero => exact cg_of_eq' R pp (by rw [pow_zero, pow_zero])
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cg_mul' R pp hpp ih h (intR_pow R hg k) hf
private theorem cg_sum' {ι F α : Type} [Field F] (R : Subring F) (pp : F) (s : Finset α)
    {f g : α → MvPowerSeries ι F} (h : ∀ i, Cg R pp (f i) (g i)) :
    Cg R pp (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose Y hY heq using h
  exact ⟨∑ i ∈ s, Y i, intR_sum' R s Y (fun i _ => hY i), by
    rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_add_distrib, Finset.mul_sum]⟩
private theorem cg_C_mul' {ι F : Type} [Field F] (R : Subring F) (pp : F) {c : F} (hc : c ∈ R)
    {f g : MvPowerSeries ι F} (h : Cg R pp f g) :
    Cg R pp (MvPowerSeries.C c * f) (MvPowerSeries.C c * g) := by
  obtain ⟨Y, hY, rfl⟩ := h
  exact ⟨MvPowerSeries.C c * Y, intR_mul' R (intR_C_of_mem R hc) hY, by ring⟩
private theorem intR_of_cg_of_intR {ι F : Type} [Field F] (R : Subring F) (pp : F) (hpp : pp ∈ R)
    {f g : MvPowerSeries ι F} (h : Cg R pp f g) (hg : IntR R g) : IntR R f := by
  obtain ⟨Y, hY, rfl⟩ := h
  exact intR_add' R hg (intR_mul' R (intR_C_of_mem R hpp) hY)
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hT1 : MuAltH p) (hT2 : DualH p)
    (hF : ∀ (n' r0 r1 : ℕ) (K' : Type) [Field K'] (R : Subring K'), FrobSumH p n' r0 r1 K' R) (hW : FrobWH p) :
    TwoSumsCondition p := by
  intro hp5 c hc n r0 r1 h2 hev B L _ _ vp hvp μ hμ0 hμ
  have hpR : (p : L) ∈ Rp p L vp := natCast_mem (Rp p L vp) p
  have hFS := hF n r0 r1 L (Rp p L vp)
  have hM := hT1 L vp hvp μ hμ0 hμ
  have hc0 : wK' p L c ∈ Rp p L vp := th_Aw_mem vp c 0
  have hc1 : wK' p L (sigW p c) ∈ Rp p L vp := th_Aw_mem vp c 1
  have hsI : ∀ (t : Fin n) (a : Fin r0) (b : Fin r1), IntR (Rp p L vp) (sSer p L t a b) :=
    fun t a b => th_sSer_int _ t a b
  have hLin0 : ∀ (w : WW p) (P : Finset (Fin n)) (e : Fin n → ℕ) (a : Fin r0) (b : Fin r1),
      IntR (Rp p L vp) (∑ t ∈ P, MvPowerSeries.C (Aw L w (e t)) * sSer p L t a b) :=
    fun w P e a b => intR_sum' _ P _ fun t _ =>
      intR_mul' _ (intR_C_of_mem _ (th_Aw_mem vp w _)) (hsI t a b)
  have hEv1 : ∀ s ∈ Pev n, ∀ d, posAdd s (2 * d) ∈ Pev n := by
    intro s hs d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [th_par_add hev]
  have hEv2 : ∀ s ∈ Pev n, ∀ d, posSub s (2 * d) ∈ Pev n := by
    intro s hs d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [th_par_sub hev]
  have hOd1 : ∀ s ∈ Pod n, ∀ d, posAdd s (2 * d) ∈ Pod n := by
    intro s hs d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [th_par_add hev]
  have hOd2 : ∀ s ∈ Pod n, ∀ d, posSub s (2 * d) ∈ Pod n := by
    intro s hs d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [th_par_sub hev]
  have hX : ∀ (r : Fin (n / 2)) (a : Fin r0) (b : Fin r1),
      Cg (Rp p L vp) (p : L) (sOf B L μ (Sum.inl (r, a, b)))
        (∑ t ∈ Pev n, MvPowerSeries.C (Aw L (B.omS r) t.val) * sSer p L t a b) := by
    intro r a b
    have h := th_claimM vp hFS hW μ hM (B.omS r) (B.fixS r) (Pev n) hEv1 hEv2 a b
    rw [← th_coordZ_inl] at h
    exact h
  have hZ : ∀ (r : Fin (n / 2)) (a : Fin r0) (b : Fin r1),
      Cg (Rp p L vp) (p : L) (sOf B L μ (Sum.inr (r, a, b)))
        (∑ t ∈ Pod n, MvPowerSeries.C (Aw L (B.om r) t.val) * sSer p L t a b) := by
    intro r a b
    have h := th_claimM vp hFS hW μ hM (B.om r) (B.fix r) (Pod n) hOd1 hOd2 a b
    rw [← th_coordZ_inr] at h
    exact h
  have hT1' : ∀ (r : Fin (n / 2)) (a : Fin r0) (b : Fin r1),
      Cg (Rp p L vp) (p : L)
        (MvPowerSeries.C (wK' p L c) * (sOf B L μ (Sum.inl (r, a, b)) * sOf B L μ (Sum.inr (r, a, b)) ^ p))
        (MvPowerSeries.C (wK' p L c) *
          ((∑ t ∈ Pev n, MvPowerSeries.C (Aw L (B.omS r) t.val) * sSer p L t a b) *
            (∑ t ∈ Pod n, MvPowerSeries.C (Aw L (B.om r) (t.val + 1)) * sSer p L t a b ^ p))) := by
    intro r a b
    have hZi : IntR (Rp p L vp) (sOf B L μ (Sum.inr (r, a, b))) :=
      intR_of_cg_of_intR _ _ hpR (hZ r a b) (hLin0 (B.om r) (Pod n) (fun t => t.val) a b)
    have hZp := cg_pow' _ _ hpR (hZ r a b) hZi (hLin0 (B.om r) (Pod n) (fun t => t.val) a b) p
    have hF1 := th_frob_lin vp hFS hW (B.om r) (Pod n) (fun t => t.val) (fun t => sSer p L t a b)
      (fun t => hsI t a b)
    have hZB := cg_trans' _ _ hZp hF1
    have hXZ := cg_mul' _ _ hpR (hX r a b) hZB
      (hLin0 (B.omS r) (Pev n) (fun t => t.val) a b) (intR_pow _ hZi p)
    exact cg_C_mul' _ _ hc0 hXZ
  have hT2' : ∀ (r : Fin (n / 2)) (a : Fin r0) (b : Fin r1),
      Cg (Rp p L vp) (p : L)
        (MvPowerSeries.C (wK' p L (sigW p c)) *
          (sOf B L μ (Sum.inr (r, a, b)) * sOf B L μ (Sum.inl (r, a, b)) ^ p))
        (MvPowerSeries.C (wK' p L (sigW p c)) *
          ((∑ t ∈ Pod n, MvPowerSeries.C (Aw L (B.om r) t.val) * sSer p L t a b) *
            (∑ t ∈ Pev n, MvPowerSeries.C (Aw L (B.omS r) (t.val + 1)) * sSer p L t a b ^ p))) := by
    intro r a b
    have hXi : IntR (Rp p L vp) (sOf B L μ (Sum.inl (r, a, b))) :=
      intR_of_cg_of_intR _ _ hpR (hX r a b) (hLin0 (B.omS r) (Pev n) (fun t => t.val) a b)
    have hXp := cg_pow' _ _ hpR (hX r a b) hXi (hLin0 (B.omS r) (Pev n) (fun t => t.val) a b) p
    have hF2 := th_frob_lin vp hFS hW (B.omS r) (Pev n) (fun t => t.val) (fun t => sSer p L t a b)
      (fun t => hsI t a b)
    have hXA := cg_trans' _ _ hXp hF2
    have hZX := cg_mul' _ _ hpR (hZ r a b) hXA
      (hLin0 (B.om r) (Pod n) (fun t => t.val) a b) (intR_pow _ hXi p)
    exact cg_C_mul' _ _ hc1 hZX
  have hAll := cg_sum' _ _ (Finset.univ : Finset (Eidx n r0 r1))
    fun e : Eidx n r0 r1 => cg_sub_multiset_valuation _ _ (hT1' e.1 e.2.1 e.2.2) (hT2' e.1 e.2.1 e.2.2)
  obtain ⟨Y, hY, heq⟩ := hAll
  obtain ⟨u, hu_def⟩ : ∃ u : Fin n → L,
      u = fun s => if IsOddPos s then wK' p L c else -wK' p L (sigW p c) := ⟨_, rfl⟩
  have hu : ∀ s, u s ∈ Rp p L vp := by
    intro s
    rw [hu_def]
    dsimp only
    split_ifs
    · exact hc0
    · exact (Rp p L vp).neg_mem hc1
  refine ⟨u, hu, Y, hY, ?_⟩
  refine heq.trans ?_
  congr 1
  have hR : (hhS p L u : MvPowerSeries (Zidx n r0 r1) L) = ∑ a : Fin r0, ∑ b : Fin r1, ∑ s : Fin n,
      MvPowerSeries.C (u s) * (sSer p L s a b ^ p * sSer p L (posAdd s 1) a b) := by
    unfold hhS
    simp only [Finset.mul_sum]
    exact triple_sum_comm _ _
  have hQ1 : ∀ t' ∈ Pod n, posAdd t' 1 ∈ Pev n := by
    intro t' ht'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
    rw [th_par_one hev]
    exact not_not.mpr ht'
  have hQ2 : ∀ t' ∈ Pev n, posAdd t' 1 ∈ Pod n := by
    intro t' ht'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
    rw [th_par_one hev]
    exact ht'
  have hD1 : ∀ t ∈ Pev n, ∀ t' ∈ Pod n,
      ∑ r, Aw L (B.omS r) t.val * Aw L (B.om r) (t'.val + 1) = if t = posAdd t' 1 then 1 else 0 := by
    intro t ht t' ht'
    have hpar : t.val % 2 = (posAdd t' 1).val % 2 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsOddPos] at ht ht'
      rw [th_odd_posAdd hev]
      omega
    rw [← th_dual_K (K' := L) hT2 hev B t (posAdd t' 1) hpar]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [th_Aw_posAdd (K' := L) (B.fix r)]
  have hD2 : ∀ t ∈ Pod n, ∀ t' ∈ Pev n,
      ∑ r, Aw L (B.om r) t.val * Aw L (B.omS r) (t'.val + 1) = if t = posAdd t' 1 then 1 else 0 := by
    intro t ht t' ht'
    have hpar : (posAdd t' 1).val % 2 = t.val % 2 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsOddPos] at ht ht'
      rw [th_odd_posAdd hev]
      omega
    have h := th_dual_K (K' := L) hT2 hev B (posAdd t' 1) t hpar
    calc ∑ r, Aw L (B.om r) t.val * Aw L (B.omS r) (t'.val + 1)
        = ∑ r, Aw L (B.omS r) (posAdd t' 1).val * Aw L (B.om r) t.val := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [th_Aw_posAdd (K' := L) (B.fixS r), mul_comm]
      _ = if posAdd t' 1 = t then 1 else 0 := h
      _ = if t = posAdd t' 1 then 1 else 0 := by
          by_cases h1 : t = posAdd t' 1
          · rw [if_pos h1, if_pos h1.symm]
          · rw [if_neg h1, if_neg (Ne.symm h1)]
  rw [hR]
  simp only [Fintype.sum_prod_type]
  rw [triple_sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e1 := th_sumR (B.omS) (B.om) (Pev n) (Pod n) hQ1 hD1 (fun t => sSer p L t a b)
  have e2 := th_sumR (B.om) (B.omS) (Pod n) (Pev n) hQ2 hD2 (fun t => sSer p L t a b)
  beta_reduce at e1 e2
  rw [e1, e2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => IsOddPos s)
    (fun s => MvPowerSeries.C (u s) * (sSer p L s a b ^ p * sSer p L (posAdd s 1) a b))]
  rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [hu_def]
    dsimp only
    rw [if_pos (Finset.mem_filter.mp hs).2]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [hu_def]
    dsimp only
    rw [if_neg (Finset.mem_filter.mp hs).2, map_neg, neg_mul]
end Formalism.MainNotions.FormalGroupSystem.Pf
