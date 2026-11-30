-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rows_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:26:07.80345+00:00
-- url     : https://prove2.me/submissions/cca59951-828f-4af9-994b-e4bb568c4b95

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Theorems.hex_52.hex_8f.Thm_Formalism_L2_SG_Pf_inner_orbit
import Theorems.hex_60.hex_71.Thm_Formalism_L2_SG_Pf_reg_alg
import Theorems.hex_d6.hex_1d.Thm_Formalism_L2_SG_Pf_orbit_eq
import Theorems.hex_f4.hex_0d.Thm_Formalism_L2_SG_Pf_glob_cyc
import Theorems.hex_f9.hex_e7.Thm_Formalism_L2_SG_Pf_glob_schur
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_26.hex_96.Thm_Formalism_L2_SG_ProjRows_isURep_of_on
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
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hP : ProjRowsR) (hUn : UnimodGf) : RowsBij := by
  classical
  intro I μf _ _ fund hfund R hR e Re hRe H _ _ _ σ dv w hU hIrr hF hw hL T hT Hs _ _ _ σs tens htens
  obtain ⟨hmul, hone, hiso⟩ := reg_alg hUn I μf fund hfund R hR
  have hRP : IsRowProj (fun g => R (g, 1)) (mInf I σ w) T := hP I μf fund hfund R hR H σ dv w hU hF hw hL T hT
  have hρ : ∀ v, IsURep (fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g)) := fun v => isURep_of_on (hU v)
  set tw := tens w with htw
  set π : I.Ginf → (I.L2 μf fund →L[ℂ] I.L2 μf fund) := fun g => R (g, 1) with hπ
  have hπmul : ∀ a b, π (a * b) = (π a).comp (π b) := by
    intro a b; simp only [hπ]; rw [← hmul, Prod.mk_mul_mk, mul_one]
  have hπiso : ∀ a F, ‖π a F‖ = ‖F‖ := fun a F => hiso _ F
  have hπone : π 1 = 1 := hone

  have hcomm : ∀ g : I.Ginf, Re.comp (π g) = (π g).comp Re := by
    intro g
    ext1 y
    refine ext_inner_left ℂ fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, hπ]
    rw [hRe.2, ← ContinuousLinearMap.adjoint_inner_left, hRe.2]
    congr 1; funext h
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply (R (1, h)),
      ← ContinuousLinearMap.comp_apply (R (g, 1)), ← hmul, ← hmul]
    congr 3
    ext <;> simp

  have hσmul : ∀ a b : I.Ginf, σs a (σs b tw) = σs (a * b) tw := by
    intro a b
    rw [orbit_eq I σ σs tens htens w b, htens.2.1, orbit_eq I σ σs tens htens w (a * b)]
    congr 1; funext v
    have := (hρ v).2.1 (a v) (b v)
    simp only at this
    rw [show (a * b) v = a v * b v from rfl, this]; rfl
  have hσ1 : σs 1 tw = tw := by
    rw [orbit_eq I σ σs tens htens w 1]
    congr 1; funext v
    have := (hρ v).1
    simp only at this
    rw [show (1 : I.Ginf) v = 1 from rfl, this]; rfl
  have hσinner : ∀ a b : I.Ginf, ⟪σs a tw, σs b tw⟫_ℂ = mInf I σ w (a⁻¹ * b) := by
    intro a b
    rw [orbit_eq I σ σs tens htens w a, orbit_eq I σ σs tens htens w b, htens.1]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact inner_orbit (fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g)) (hρ v).2.1 (hρ v).2.2.1 (a v) (b v) (w v) (w v)
  have hcyc := glob_cyc I σ w hU hIrr hw σs tens htens

  have hTA : ∀ A : Hs →L[ℂ] I.L2 μf fund, (∀ g, A.comp (σs g) = (π g).comp A) → T (A tw) = A tw := by
    intro A hA
    refine ext_inner_left ℂ fun x => ?_
    rw [hT x (A tw)]
    have e1 : ∀ g : I.Ginf, phInf I σ w dv g * ⟪x, π g (A tw)⟫_ℂ =
        phInf I σ w dv g * ⟪ContinuousLinearMap.adjoint A x, σs g tw⟫_ℂ := by
      intro g
      rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply (π g) A, ← hA g,
        ContinuousLinearMap.comp_apply]
    simp_rw [e1]
    rw [(glob_schur I σ dv w hU hF hw hL σs tens htens _).2, ContinuousLinearMap.adjoint_inner_left]

  have hexists : ∀ z, T z = z → ∃ A : Hs →L[ℂ] I.L2 μf fund, (∀ g, A.comp (σs g) = (π g).comp A) ∧ A tw = z := by
    intro z hz
    have hpair : ∀ a b : I.Ginf, ⟪π a z, π b z⟫_ℂ = ⟪z, z⟫_ℂ * ⟪σs a tw, σs b tw⟫_ℂ := by
      intro a b
      rw [inner_orbit π hπmul hπiso, hσinner]
      calc ⟪z, π (a⁻¹ * b) z⟫_ℂ = ⟪T z, π (a⁻¹ * b) (T z)⟫_ℂ := by rw [hz]
        _ = ⟪z, T (π (a⁻¹ * b) (T z))⟫_ℂ := hRP.1 _ _
        _ = ⟪z, (T.comp ((π (a⁻¹ * b)).comp T)) z⟫_ℂ := rfl
        _ = mInf I σ w (a⁻¹ * b) * ⟪z, z⟫_ℂ := by
          rw [hRP.2.2 (a⁻¹ * b)]
          rw [ContinuousLinearMap.smul_apply, inner_smul_right, hz]
        _ = ⟪z, z⟫_ℂ * mInf I σ w (a⁻¹ * b) := mul_comm _ _
    let Φ₁ : (I.Ginf →₀ ℂ) →ₗ[ℂ] Hs := Finsupp.linearCombination ℂ fun g => σs g tw
    let Φ₂ : (I.Ginf →₀ ℂ) →ₗ[ℂ] I.L2 μf fund := Finsupp.linearCombination ℂ fun g => π g z
    have hkey : ∀ c c', ⟪Φ₂ c, Φ₂ c'⟫_ℂ = ⟪z, z⟫_ℂ * ⟪Φ₁ c, Φ₁ c'⟫_ℂ := by
      intro c c'
      simp only [Φ₁, Φ₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hpair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
    have hnorm : ∀ c, ‖Φ₂ c‖ = ‖z‖ * ‖Φ₁ c‖ := by
      intro c
      have h := hkey c c
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      have h' : ‖Φ₂ c‖ ^ 2 = (‖z‖ * ‖Φ₁ c‖) ^ 2 := by rw [mul_pow]; exact_mod_cast h
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
    have hker : LinearMap.ker Φ₁ ≤ LinearMap.ker Φ₂ := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      rw [← norm_eq_zero, hnorm, hc, norm_zero, mul_zero]
    let B : LinearMap.range Φ₁ →ₗ[ℂ] I.L2 μf fund :=
      ((LinearMap.ker Φ₁).liftQ Φ₂ hker).comp (Φ₁.quotKerEquivRange.symm : LinearMap.range Φ₁ →ₗ[ℂ] _)
    have hB : ∀ c, B ⟨Φ₁ c, LinearMap.mem_range_self Φ₁ c⟩ = Φ₂ c := by
      intro c
      simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image,
        Submodule.mkQ_apply, Submodule.liftQ_apply]
    have hBn : ∀ y, ‖B y‖ ≤ ‖z‖ * ‖y‖ := by
      rintro ⟨_, c, rfl⟩
      rw [hB, hnorm]
      rfl
    let BL : LinearMap.range Φ₁ →L[ℂ] I.L2 μf fund := B.mkContinuous ‖z‖ hBn
    let eL : LinearMap.range Φ₁ →L[ℂ] Hs := (LinearMap.range Φ₁).subtypeL
    have hdense : DenseRange eL := by
      have h1 : Set.range eL = (LinearMap.range Φ₁ : Set Hs) := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      rw [DenseRange, h1, Finsupp.range_linearCombination, Submodule.dense_iff_topologicalClosure_eq_top]
      exact hcyc
    have hui : IsUniformInducing eL := isUniformEmbedding_subtype_val.isUniformInducing
    let A := BL.extend eL
    have hAk : ∀ k, A (σs k tw) = π k z := by
      intro k
      have h1 : σs k tw = eL ⟨Φ₁ (Finsupp.single k 1), LinearMap.mem_range_self Φ₁ _⟩ := by
        simp [eL, Φ₁]
      rw [h1, ContinuousLinearMap.extend_eq BL hdense hui]
      show B _ = _
      rw [hB]
      simp [Φ₂]
    refine ⟨A, fun h => ?_, ?_⟩
    ·
      have hker2 : (Submodule.span ℂ (Set.range fun g : I.Ginf => σs g tw)).topologicalClosure ≤
          LinearMap.ker ((A.comp (σs h) - (π h).comp A : Hs →L[ℂ] I.L2 μf fund) : Hs →ₗ[ℂ] I.L2 μf fund) := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (ContinuousLinearMap.isClosed_ker _)
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
        rw [hσmul, hAk, hAk, hπmul, ContinuousLinearMap.comp_apply, sub_self]
      rw [hcyc] at hker2
      ext1 u
      have := hker2 (Submodule.mem_top (x := u))
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
      exact sub_eq_zero.1 this
    · have := hAk 1
      rwa [hσ1, hπone, ContinuousLinearMap.one_apply] at this

  have hmemE : ∀ S, S ∈ I.eHom σs μf fund R Re ↔
      ∃ A : Hs →L[ℂ] I.L2 μf fund, (∀ g, A.comp (σs g) = (π g).comp A) ∧ Re.comp A = S := by
    intro S
    simp only [AutInst.eHom, Submodule.mem_map]
    rfl
  constructor
  ·
    rw [injective_iff_map_eq_zero]
    rintro ⟨S, hS⟩ h0
    obtain ⟨A, hA, rfl⟩ := (hmemE S).1 hS
    have h0' : (Re.comp A) tw = 0 := h0
    apply Subtype.ext
    show Re.comp A = 0
    have hker2 : (Submodule.span ℂ (Set.range fun g : I.Ginf => σs g tw)).topologicalClosure ≤
        LinearMap.ker ((Re.comp A : Hs →L[ℂ] I.L2 μf fund) : Hs →ₗ[ℂ] I.L2 μf fund) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      rw [← ContinuousLinearMap.comp_apply (Re.comp A), ContinuousLinearMap.comp_assoc, hA k,
        ← ContinuousLinearMap.comp_assoc, hcomm k, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_apply, h0', map_zero]
    rw [hcyc] at hker2
    ext1 u
    have := LinearMap.mem_ker.1 (hker2 (Submodule.mem_top (x := u)))
    rw [ContinuousLinearMap.coe_coe] at this
    rw [this, ContinuousLinearMap.zero_apply]
  ·
    ext v
    constructor
    · rintro ⟨⟨S, hS⟩, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (hmemE S).1 hS
      refine ⟨A tw, ?_⟩
      show Re (T (A tw)) = Re (A tw)
      rw [hTA A hA]
    · rintro ⟨y, rfl⟩
      have hz : T (T y) = T y := by
        have := hRP.2.1
        rw [← ContinuousLinearMap.comp_apply, this]
      obtain ⟨A, hA, hAw⟩ := hexists (T y) hz
      refine ⟨⟨Re.comp A, (hmemE _).2 ⟨A, hA, rfl⟩⟩, ?_⟩
      show Re (A tw) = Re (T y)
      rw [hAw]
end Formalism.L2.SG.Pf
