-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.loc_of_bir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:34:49.926491+00:00
-- url     : https://prove2.me/submissions/4abb24af-d1d2-4c1b-8a79-c60e58cfc5bd

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_ec.hex_4e.Thm_Formalism_L2_Pj_CurveLoc_weight_zero_section_mul_inv
import Theorems.hex_78.hex_86.Thm_Formalism_L2_Pj_CurveLoc_rzMap_secOf_zero
import Theorems.hex_26.hex_bf.Thm_Formalism_L2_Pj_CurveLoc_den_one
import Theorems.hex_35.hex_ea.Thm_Formalism_L2_Pj_CurveLoc_good_phi
import Theorems.hex_90.hex_de.Thm_Formalism_L2_Pj_CurveLoc_good_add
import Theorems.hex_a2.hex_e5.Thm_Formalism_L2_Pj_CurveLoc_good_mul
import Theorems.hex_c5.hex_22.Thm_Formalism_L2_Pj_CurveLoc_good_pow
import Theorems.hex_e9.hex_4a.Thm_Formalism_L2_Pj_CurveLoc_good_smul
import Theorems.hex_6c.hex_ee.Thm_Formalism_L2_Pj_CurveLoc_good_psi
import Theorems.hex_c9.hex_69.Thm_Formalism_L2_Pj_CurveLoc_good_invS
import Theorems.hex_7c.hex_68.Thm_Formalism_L2_Pj_CurveLoc_tmul_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution (hB : BirAt X N w gF) (hC : CountQAt X la N w gF) (r : RZs X la N Ω gF w) :
    ∃ a p : ↥(Frac0 X la w), (∀ 𝔮 : Ideal ↥(Frac0 X la w), 𝔮.IsPrime → Jid X la w ≤ 𝔮 →
      RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮 → p ∉ 𝔮) ∧ phiZ X la N Ω gF w p * r = phiZ X la N Ω gF w a := by
  by_cases hk : ∃ k, gF (X.inc wL (w k)) ≠ 0
  · obtain ⟨k0, hk0⟩ := hk
    have hRZ : ∀ x : RZ X la N Ω, Good X la N w gF (algebraMap (RZ X la N Ω) (RZs X la N Ω gF w) x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; simpa using good_phi X la N w gF 0
      | tmul κ v =>
        induction v using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, map_zero]; simpa using good_phi X la N w gF 0
        | tmul l ω =>
          rw [tmul_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
          exact good_smul X la N w gF _ (good_psi X la N w gF hB hC ω)
        | add v₁ v₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add]; exact good_add X la N w gF h₁ h₂
      | add x y hx hy => rw [map_add]; exact good_add X la N w gF hx hy
    obtain ⟨⟨x, y⟩, hr⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (rzMap X la N Ω gF (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0))) r
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp y.2
    have e : r = algebraMap (RZ X la N Ω) (RZs X la N Ω gF w) x * invS X la N w gF ^ n := by
      rw [← hr]
      show IsLocalization.mk' (RZs X la N Ω gF w) x y = _
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, map_pow, mul_assoc, ← mul_pow, mul_comm (invS X la N w gF),
        weight_zero_section_mul_inv, one_pow, mul_one]
    rw [e]
    obtain ⟨a, p, hp, he⟩ :=
      good_mul X la N w gF (hRZ x) (good_pow X la N w gF (good_invS X la N w gF hB hC k0 hk0) n)
    exact ⟨a, p, hp, he⟩
  · push Not at hk
    have hz : rzMap X la N Ω gF (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0) = 0 := rzMap_secOf_zero X la N gF w hk
    have h2 : algebraMap (RZ X la N Ω) (RZs X la N Ω gF w) (rzMap X la N Ω gF (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0)) = 0 :=
      (congrArg (algebraMap (RZ X la N Ω) (RZs X la N Ω gF w)) hz).trans (map_zero _)
    have h0 : (1 : RZs X la N Ω gF w) = 0 := by
      rw [← weight_zero_section_mul_inv X la N w gF, h2, zero_mul]
    have := subsingleton_of_zero_eq_one h0.symm
    exact ⟨0, 1, den_one X la N w gF, Subsingleton.elim _ _⟩
end Formalism.L2.Pj.CurveLoc
