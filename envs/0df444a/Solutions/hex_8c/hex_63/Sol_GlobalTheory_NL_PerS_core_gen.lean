-- Prove2me | solution 1 for GlobalTheory.NL.PerS.core_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:03.18957+00:00
-- url     : https://prove2.me/submissions/34fe47cd-ca5f-4843-9c93-d8b1d52ecdf8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_26.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevel
import Theorems.hex_fd.hex_72.Thm_GlobalTheory_NL_PerS_mulVR_tmul
import Theorems.hex_f6.hex_dd.Thm_GlobalTheory_NL_PerS_mulVR_mulVR
import Theorems.hex_70.hex_f4.Thm_GlobalTheory_NL_PerS_mulVR_one
import Theorems.hex_97.hex_52.Thm_GlobalTheory_NL_PerS_mulVR_comm
import Theorems.hex_51.hex_e8.Thm_GlobalTheory_NL_PerS_mulVR_compKer
import Theorems.hex_d1.hex_f3.Thm_GlobalTheory_NL_PerS_mulVR_FilV
import Theorems.hex_d6.hex_3d.Thm_GlobalTheory_NL_PerS_mulVR_sup
import Theorems.hex_27.hex_80.Thm_GlobalTheory_NL_PerS_mem_gen
import Theorems.hex_ab.hex_06.Thm_GlobalTheory_NL_PerS_mulVR_gen
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_NL_PerS_gen_form
import Theorems.hex_e0.hex_78.Thm_P2M_GlobalTheory_NL_PerS_act__dR_6efba98307f0
import Theorems.hex_84.hex_d4.Thm_GlobalTheory_NL_PerS_deRham_fil_zero_pow_mem
import Theorems.hex_5c.hex_02.Thm_P2M_GlobalTheory_NL_PerS__dR_mem_FilV_94d9e4e63be4
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_84.hex_59.Thm_GlobalTheory_Cyc_Decomp_TWincl_injective
import Theorems.hex_10.hex_cb.Thm_GlobalTheory_Cyc_Decomp_TWincl_smul
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_06.hex_26.Thm_GlobalTheory_NL_SandArb_map_mulLeft
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PerS
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {W : LocWach PD LL O v n} {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.PerS
theorem _root_.solution (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n)
    (ζ : LL) (ι : LL →ₐ[Qp] BdR) (hιK : ∀ c : K₀, ι (W.emb i c) = algebraMap K₀ BdR c) (hζ : ι ζ = zS)
    (hι : ∀ c, ι c ∈ PD.Fil 0) (hA : ∀ w, ιdR w ∈ PD.Fil 0) (u : BdR) (hu0 : u ∈ PD.Fil 0)
    (hu : ιdR p1 * u = 1) (m : ℕ) (hinj : Function.Injective inclR)
    (c : RW) (hc : c = (inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ m)
    (hS1 : ∀ x ∈ W.N T, ∃ y : TW (O ⊗[Zl] Ai) T,
      TWincl inclR T y = TensorProduct.map (LinearMap.mulLeft O c) LinearMap.id (E.jD T x))
    (hS2 : ∀ t : ↥T.L.T, (c ⊗ₜ[O] t : TW RW T) ∈ Submodule.span O {z : TW RW T | ∃ a : O ⊗[Zl] Ai,
      ∃ y ∈ W.N T, z = TensorProduct.map (LinearMap.mulLeft O (inclR a)) LinearMap.id (E.jD T y)}) :
    ∃ Ψ : ↥(W.N T) → T.V ⊗[Qp] BdR, (∀ x, Ψ x ∈ FilV PD (LL := LL) (V := T.V) 0) ∧
      (∀ z ∈ FilV PD (LL := LL) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → BdR) (x : Fin m → ↥(W.N T)),
        (∀ j, b j ∈ PD.Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧
      ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → Ct.levB T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ,
        mulVR T (tS ^ a) (Ψ x) - ∑ r ∈ Finset.range M,
          mulVR T (tS ^ r) (ιV PD (LL := LL) (V := T.V) (Ct.levB T i ζ x ((r : ℤ) - (a : ℤ)))) ∈
        compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) ((M : ℤ) - c) := by
  subst hc
  replace hS1 : ∀ x ∈ W.N T, ∃ y : TW (O ⊗[Zl] Ai) T,
      TWincl inclR T y = (inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ m • E.jD T x :=
    fun x hx => (hS1 x hx).imp fun y hy => hy.trans (GlobalTheory.NL.SandArb.map_mulLeft _ _)
  replace hS2 : ∀ t : ↥T.L.T, (((inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ m) ⊗ₜ[O] t : TW RW T) ∈
      Submodule.span O {z : TW RW T | ∃ a : O ⊗[Zl] Ai, ∃ y ∈ W.N T, z = inclR a • E.jD T y} := fun t => by
    simpa only [GlobalTheory.NL.SandArb.map_mulLeft] using hS2 t
  choose Y hY using fun x : ↥(W.N T) => hS1 x x.2
  have hp0 := hA p1
  let Ψ : ↥(W.N T) → T.V ⊗[Qp] BdR := fun x => mulVR T (u ^ m) (Ct.βdR T (Y x))
  have hΨβ : ∀ x, Ct.βdR T (Y x) = mulVR T (ιdR p1 ^ m) (Ψ x) := fun x => by
    simp only [Ψ]
    rw [mulVR_mulVR, ← mul_pow, hu, one_pow, mulVR_one]
  refine ⟨Ψ, fun x => ?_, fun z hz => ?_, fun x a hex => ?_⟩
  · have := mulVR_FilV T (deRham_fil_zero_pow_mem PD hu0 m) (βdR_mem_FilV Ct T hA (Y x))
    rwa [zero_add] at this
  · apply gen_form T ι hι Ψ
    have hA' : ∀ Z ∈ Submodule.span O {z : TW RW T | ∃ a : O ⊗[Zl] Ai, ∃ y ∈ W.N T, z = inclR a • E.jD T y},
        ∃ Yv ∈ Submodule.span O {Yv : TW (O ⊗[Zl] Ai) T | ∃ (a : O ⊗[Zl] Ai) (x : ↥(W.N T)), Yv = a • Y x},
          TWincl inclR T Yv = (inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ m • Z := by
      intro Z hZ
      induction hZ using Submodule.span_induction with
      | mem Z hZ =>
        obtain ⟨a, y, hy, rfl⟩ := hZ
        refine ⟨a • Y ⟨y, hy⟩, Submodule.subset_span ⟨a, ⟨y, hy⟩, rfl⟩, ?_⟩
        rw [GlobalTheory.Cyc.Decomp.TWincl_smul, hY, smul_smul, smul_smul, mul_comm]
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, smul_zero]⟩
      | add Z Z' _ _ h h' =>
        obtain ⟨Yv, hYv, e⟩ := h
        obtain ⟨Yv', hYv', e'⟩ := h'
        exact ⟨Yv + Yv', add_mem hYv hYv', by rw [map_add, e, e', smul_add]⟩
      | smul o Z _ h =>
        obtain ⟨Yv, hYv, e⟩ := h
        refine ⟨o • Yv, Submodule.smul_mem _ o hYv, ?_⟩
        rw [map_smul, e, smul_comm]
    have hB : ∀ Yv ∈ Submodule.span O {Yv : TW (O ⊗[Zl] Ai) T | ∃ (a : O ⊗[Zl] Ai) (x : ↥(W.N T)), Yv = a • Y x},
        ∀ b ∈ PD.Fil 0, mulVR T b (Ct.βdR T Yv) ∈ Gen PD T ι Ψ := by
      intro Yv hYv
      induction hYv using Submodule.span_induction with
      | mem Yv hYv =>
        obtain ⟨a, x, rfl⟩ := hYv
        intro b hb
        obtain ⟨β, hβ, hβY⟩ := act_βdR Ct T ι hι hA a
        have e : mulVR T b (Ct.βdR T (a • Y x)) = mulVR T b (Ct.βdR T (a • Y x) - mulVR T β (Ct.βdR T (Y x))) +
            mulVR T (b * (β * ιdR p1 ^ m)) (Ψ x) := by
          rw [map_sub, hΨβ x]
          simp only [mulVR_mulVR, mul_assoc]
          abel
        rw [e]
        refine add_mem (Submodule.mem_sup_left (mulVR_compKer T ι b (hβY _))) (mem_gen T ι Ψ ?_ x)
        have h1 := PD.Fil_mul _ _ _ _ hβ (deRham_fil_zero_pow_mem PD hp0 m)
        have h2 := PD.Fil_mul _ _ _ _ hb h1
        simpa using h2
      | zero => intro b hb; rw [map_zero, map_zero]; exact zero_mem _
      | add Yv Yv' _ _ h h' => intro b hb; rw [map_add, map_add]; exact add_mem (h b hb) (h' b hb)
      | smul o Yv _ h =>
        intro b hb
        obtain ⟨β, hβ, hβY⟩ := act_βdR Ct T ι hι hA (algebraMap O (O ⊗[Zl] Ai) o)
        rw [← algebraMap_smul (O ⊗[Zl] Ai) o Yv]
        have e : mulVR T b (Ct.βdR T (algebraMap O (O ⊗[Zl] Ai) o • Yv)) =
            mulVR T b (Ct.βdR T (algebraMap O (O ⊗[Zl] Ai) o • Yv) - mulVR T β (Ct.βdR T Yv)) +
            mulVR T (b * β) (Ct.βdR T Yv) := by
          rw [map_sub, mulVR_mulVR, sub_add_cancel]
        rw [e]
        refine add_mem (Submodule.mem_sup_left (mulVR_compKer T ι b (hβY _))) (h _ ?_)
        simpa using PD.Fil_mul _ _ _ _ hb hβ
    have ht1 : ∀ t : ↥T.L.T, ((t : T.V) ⊗ₜ[Qp] (1 : BdR)) ∈ Gen PD T ι Ψ := by
      intro t
      obtain ⟨Yv, hYv, e⟩ := hA' _ (hS2 t)
      have hYv' : Yv = (((1 : O) ⊗ₜ[Zl] p1) ^ m * ((1 : O) ⊗ₜ[Zl] p1) ^ m) ⊗ₜ[O] t := by
        apply GlobalTheory.Cyc.Decomp.TWincl_injective inclR hinj T
        rw [e, TensorProduct.smul_tmul', smul_eq_mul]
        simp only [TWincl, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, map_mul, map_pow]
      have hum : u ^ m * u ^ m ∈ PD.Fil 0 := by
        simpa using PD.Fil_mul _ _ _ _ (deRham_fil_zero_pow_mem PD hu0 m) (deRham_fil_zero_pow_mem PD hu0 m)
      have key := hB Yv hYv (u ^ m * u ^ m) hum
      convert key using 1
      rw [hYv', Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
        Ct.βdR_tmul, one_smul, mulVR_tmul, map_mul, map_pow]
      congr 1
      calc (1 : BdR) = (ιdR p1 * u) ^ m * (ιdR p1 * u) ^ m := by rw [hu, one_pow, one_mul]
        _ = _ := by ring
    have hv : ∀ v : T.V, v ⊗ₜ[Qp] (1 : BdR) ∈ Gen PD T ι Ψ := by
      intro v
      have hv' : v ∈ Submodule.span LL (T.L.T : Set T.V) := by rw [T.L.span]; trivial
      induction hv' using Submodule.span_induction with
      | mem v hv => exact ht1 ⟨v, hv⟩
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add v v' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
      | smul c v _ h => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c h
    obtain ⟨w, rfl⟩ := hz
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul v c =>
      have : AlgebraTensorModule.map (LinearMap.id : T.V →ₗ[LL] T.V) ((PD.Fil 0).restrictScalars Qp).subtype
          (v ⊗ₜ c) = mulVR T (c : BdR) (v ⊗ₜ 1) := by
        rw [mulVR_tmul, mul_one]; rfl
      rw [this]
      exact mulVR_gen T ι Ψ c.2 (hv v)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · have hlev : ∀ r : ℤ, r < -(a : ℤ) → W.levN T i ζ x r = 0 := fun r hr => by
      rw [Ct.levN_eq, hex r hr, map_zero]
    obtain ⟨c, hc⟩ := Ct.levN_dR T hT i ζ ι hιK hζ x m (Y x) (hY x) a hlev
    refine ⟨c, fun M => ?_⟩
    have h1 := mulVR_sup T ι (deRham_fil_zero_pow_mem PD hu0 m) (hc M)
    convert h1 using 1
    rw [map_sub, mulVR_comm T (u ^ m) (tS ^ a), mulVR_mulVR T (u ^ m) (ιdR p1 ^ m), ← mul_pow,
      mul_comm u, hu, one_pow, mulVR_one]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Ct.levN_eq]
end GlobalTheory.NL.PerS
