-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:33.535425+00:00
-- url     : https://prove2.me/submissions/44e78f00-9bea-402e-b24d-3c4773d38bf7

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis
import Theorems.hex_1b.hex_9c.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_t_sum
import Theorems.hex_f0.hex_a0.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_sum
import Theorems.hex_86.hex_ce.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_smul_letter
import Theorems.hex_8d.hex_0e.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_expand
import Theorems.hex_f0.hex_96.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_regroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_a7.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_letE_idem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {i : ZMod n} {r : ℕ} {e : Fin r → C.V}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {π' : LetA O n} (hP3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T π')
    (hBasis : Module.Basis (Fin r) (PowerSeries O) ↥((latOf C).N i))
    (hBasis_e : ∀ k, (hBasis k : C.V) = e k) (o : Fin r → O)
    (h0 : ∑ k, algebraMap O LL (o k) • W.cmp T ⟨C.t i (e k), lvBasis_e_mem hBasis hBasis_e k⟩ = 0) :
    ∀ l, o l = 0 := by
  obtain ⟨⟨m, b, hbN, huniq, hΔ⟩, -⟩ := hP9
  have hm := lvBasis_e_mem hBasis hBasis_e
  have hoN : ∀ k, o k • C.t i (e k) ∈ W.N T := fun k => (W.N T).smul_of_tower_mem (o k) (hm k)
  have hwN : ∑ k, o k • C.t i (e k) ∈ W.N T := Submodule.sum_mem _ fun k _ => hoN k
  have hcw : W.cmp T ⟨_, hwN⟩ = 0 := by
    rw [lvBasis_cmp_sum _ hoN, ← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← W.cmp_smul]
    rfl
  obtain ⟨y, hyN, hy⟩ := Submodule.mem_map.1 (hP3.1 ⟨_, hwN⟩ hcw)
  have hy' : (letπ : LetA O n) • y = ∑ k, o k • C.t i (e k) := hy
  have hxΔ : ∀ k, ∃ a : Fin m → LetA O n, (∀ j, Formalism.MainNotions.DeltaInvariantLattices.InAΔ W (a j)) ∧
      C.t i (e k) = ∑ j, a j • b j := fun k => hΔ _ ⟨hm k, fun δ hδ => C.t_Δ i (e k) δ hδ⟩
  choose β hβΔ hβ using hxΔ
  obtain ⟨αy, hαy, -⟩ := huniq y hyN
  obtain ⟨αw, -, huw⟩ := huniq _ hwN
  have hw1 : ∑ k, o k • C.t i (e k) = ∑ j, (∑ k, o k • β k j) • b j := by
    simp only [hβ, Finset.smul_sum, ← smul_assoc, Finset.sum_smul]
    exact Finset.sum_comm
  have hw2 : ∑ k, o k • C.t i (e k) = ∑ j, ((letπ : LetA O n) * αy j) • b j := by
    rw [← hy', hαy, Finset.smul_sum]
    simp only [smul_smul]
  have hcoef : ∀ j, ∑ k, o k * PowerSeries.constantCoeff (β k j i) = 0 := by
    intro j
    have h1 := congrFun (congrFun ((huw _ hw1).trans (huw _ hw2).symm) j) i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, letπ] at h1
    have h2 := congrArg PowerSeries.constantCoeff h1
    simpa [map_sum, PowerSeries.smul_eq_C_mul] using h2
  have hG : ∀ j, ∃ g : Fin r → PowerSeries O,
      (letE i : LetA O n) • b j = ∑ l, (baseIdOf hR).d (g l) • C.t i (e l) := fun j =>
    lvBasis_expand hBasis hBasis_e ((W.N T).smul_mem _ (hbN j).1) (lvBasis_letE_idem i _)
      (fun δ hδ => by rw [γD_smulA W, γA_letE W, (hbN j).2 δ hδ])
  choose g hg using hG
  have hid : ∀ k l, ∑ j, PowerSeries.constantCoeff (β k j i) * PowerSeries.constantCoeff (g j l) =
      if k = l then 1 else 0 := by
    intro k l
    have hc : ∀ l', (∑ j, β k j * (baseIdOf hR).d (g j l')) ∈ W.AΔ := fun l' =>
      Subalgebra.sum_mem _ fun j _ =>
        Subalgebra.mul_mem _ (hβΔ k j) (diag_mem_AΔ (ιOf_inv hR (g j l')))
    have hinv : ∀ l', Inv1 W ((∑ j, β k j * (baseIdOf hR).d (g j l')) i) := by
      intro l' δ hδ
      have hA : ∀ δ ∈ W.DelF, W.γA δ (∑ j, β k j * (baseIdOf hR).d (g j l')) =
          ∑ j, β k j * (baseIdOf hR).d (g j l') := hc l'
      have h := congrFun (hA δ hδ) i
      simpa [LocWach.γA, letγ] using h
    choose h hh using fun l' => ιOf_full hR _ (hinv l')
    have hx : C.t i (e k) = C.t i (∑ l', h l' • e l') := by
      rw [lvBasis_t_sum]
      conv_lhs => rw [← C.t_letter i (e k), hβ k, lvBasis_regroup b g hg (β k)]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [C.t_smul]
      refine lvBasis_smul_letter ?_ (C.t_letter i (e l'))
      rw [← hh l']
      rfl
    have he : hBasis k = ∑ l', h l' • hBasis l' := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, hBasis_e]
      exact C.t_inj i hx
    have hrep := congrArg (fun z => hBasis.repr z l) he
    simp only [hBasis.repr_self, hBasis.repr_sum_self] at hrep
    have hcc : PowerSeries.constantCoeff ((∑ j, β k j * (baseIdOf hR).d (g j l)) i) =
        if k = l then 1 else 0 := by
      rw [← hh l, ιOf_const, ← hrep, Finsupp.single_apply]
      split_ifs <;> simp
    rw [← hcc]
    simp only [Finset.sum_apply, Pi.mul_apply, map_sum, map_mul, BaseId.d_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (baseIdOf hR).ι = ιOf hR from rfl, ιOf_const]
  intro l
  calc o l = ∑ k, o k * (if k = l then 1 else 0) := by simp
    _ = ∑ k, o k * ∑ j, PowerSeries.constantCoeff (β k j i) * PowerSeries.constantCoeff (g j l) := by
        simp only [hid]
    _ = ∑ j, (∑ k, o k * PowerSeries.constantCoeff (β k j i)) * PowerSeries.constantCoeff (g j l) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hcoef]
end Formalism.MainNotions.N.Ln03.Pf
