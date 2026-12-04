-- Prove2me | solution 1 for GlobalTheory.Mem.LevFin.finiteIndex_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:12:39.130998+00:00
-- url     : https://prove2.me/submissions/f4177ba9-25df-40e5-a089-e519e56756ec

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Theorems.hex_76.hex_b9.Thm_GlobalTheory_Mem_LevFin_exists_int_congr
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_Mem_LevFin_intAt_neg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_01.hex_6b.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd
import Theorems.hex_09.hex_db.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
import Theorems.hex_bb.hex_c5.Thm_P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
namespace GlobalTheory.Mem.LevFin
theorem _root_.solution {n c : ℕ} (hc : (c : E) ≠ 0) (H : Subgroup (GLint E n P))
    (hH : ∀ κ : GLint E n P, (∀ x ∈ stdAt E n P, (c : E)⁻¹ • (κ.1 x - x) ∈ stdAt E n P) → κ ∈ H) : H.FiniteIndex := by
  classical
  have hq' : ((c : ℕ) : 𝓞 E) ≠ 0 := fun h0 => hc (by simpa using congrArg (algebraMap (𝓞 E) E) h0)
  have hfin : Finite (𝓞 E ⧸ Ideal.span {((c : ℕ) : 𝓞 E)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hq')
  have he : ∀ i : Fin n, (Pi.single i 1 : Sp E n) ∈ stdAt E n P := by
    intro i
    rw [mem_stdAt']
    intro l
    rw [Pi.single_apply]
    split_ifs
    · exact intAt_one'
    · exact intAt_zero'
  choose r hr using fun (κ : GLint E n P) (i l : Fin n) =>
    exists_int_congr (P := P) hc (mem_stdAt'.1 ((κ.2 _).2 (he i)) l)
  let f : GLint E n P → Fin n → Fin n → 𝓞 E ⧸ Ideal.span {((c : ℕ) : 𝓞 E)} :=
    fun κ i l => Ideal.Quotient.mk _ (r κ i l)
  have key : ∀ a b, f a = f b → a⁻¹ * b ∈ H := by
    intro a b hab
    have h1 : ∀ i l, IntAt P ((c : E)⁻¹ * (b.1 (Pi.single i 1) l - a.1 (Pi.single i 1) l)) := by
      intro i l
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun hab i) l))
      have ht' := congrArg (algebraMap (𝓞 E) E) ht
      simp only [map_mul, map_natCast, map_sub] at ht'
      have := ((hr b i l).add (intAt_neg (hr a i l))).add (intAt_neg (IntAt.coe P t))
      convert this using 1
      field_simp
      linear_combination ht'
    refine hH _ fun x hx => ?_
    refine (a.2 _).1 ?_
    have e : a.1 ((c : E)⁻¹ • ((a⁻¹ * b).1 x - x)) = (c : E)⁻¹ • (b.1 x - a.1 x) := by
      rw [map_smul, map_sub]
      congr 2
      exact LinearEquiv.apply_symm_apply _ _
    rw [e, mem_stdAt']
    intro l
    have ex : x = ∑ i, x i • (Pi.single i 1 : Sp E n) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    have e2 : ((c : E)⁻¹ • (b.1 x - a.1 x)) l =
        ∑ i, x i * ((c : E)⁻¹ * (b.1 (Pi.single i 1) l - a.1 (Pi.single i 1) l)) := by
      conv_lhs => rw [ex]
      simp only [map_sum, map_smul, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e2]
    exact Finset.sum_induction _ (IntAt P) (fun _ _ => IntAt.add) intAt_zero' fun i _ =>
      (mem_stdAt'.1 hx i).mul (h1 i l)
  have : Finite (GLint E n P ⧸ H) := by
    refine Finite.of_injective (fun z : GLint E n P ⧸ H => f z.out) fun z z' h => ?_
    rw [← z.out_eq, ← z'.out_eq]
    exact QuotientGroup.eq.2 (key _ _ h)
  exact Subgroup.finiteIndex_of_finite_quotient
end GlobalTheory.Mem.LevFin
