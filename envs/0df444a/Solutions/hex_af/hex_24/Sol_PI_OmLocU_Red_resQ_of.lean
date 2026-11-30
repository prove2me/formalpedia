-- Prove2me | solution 1 for PI.OmLocU.Red.resQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:23.049257+00:00
-- url     : https://prove2.me/submissions/3b2403fd-334c-48ec-83d9-6cd4adfe8888

import Mathlib
import Definitions.hex_6b.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QSplitHolds
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_07.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntRes
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_c3.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfTheta
import Theorems.hex_5c.hex_25.Thm_PI_OmLocU_Red_redR_surj
import Theorems.hex_3b.hex_0b.Thm_P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
import Theorems.hex_3a.hex_5d.Thm_P2M_PI_OmLocU_Red_inclR_alg__88c986b3a87a
import Theorems.hex_dd.hex_9f.Thm_PI_OmLocU_Red_sigR_sc
import Theorems.hex_54.hex_8a.Thm_PI_OmLocU_Red_sigR_incl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_cc.Thm_PI_OmLocU_Orb_gen_mem
import Theorems.hex_06.hex_a6.Thm_PI_OmLocU_Orb_oSub
import Theorems.hex_29.hex_31.Thm_PI_OmLocU_Red_fix_int
import Theorems.hex_6f.hex_7b.Thm_PI_OmLocU_Red_sigQ_alg
import Theorems.hex_5d.hex_fb.Thm_PI_OmLocU_Red_sigQ_mk
import Theorems.hex_20.hex_fb.Thm_PI_OmLocU_Red_sig_sig
import Theorems.hex_62.hex_c8.Thm_PI_OmLocU_mem_unifO_iff
import Theorems.hex_33.hex_d2.Thm_PI_OmLocU_oev_add
import Theorems.hex_eb.hex_d1.Thm_PI_OmLocU_sc_mul_mem_oEv
import Theorems.hex_af.hex_8d.Thm_P2M_RH_PI_OmLocU_sigR_sc_089b62e38787a358
import Theorems.hex_ca.hex_fe.Thm_PI_VolStabSW_mem_O_iO
import Theorems.hex_8f.hex_d0.Thm_PI_VolStabSW_red_eq_zero_iff
import Theorems.hex_0d.hex_3d.Thm_PI_VolStabSW_red_iO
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
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution (hT : ThetaBas σ J ψ v) : ResQ σ J ψ v := by
  intro hstd hun ϖ hϖ
  obtain ⟨θ, h1, h2, h3, h4⟩ := hT hstd hun
  set iθ : Fv F v ⊗[F] E := inclR (F := F) (Fv F v) (θ : E) with hiθ
  have hss : sigO σ (sigO σ θ) = θ := RingOfIntegers.ext (by simp only [sigO_coe]; exact sig_sig σ hstd.1 _)
  obtain ⟨t, ht⟩ := fix_int σ hstd.1 (θ + sigO σ θ) (by rw [map_add, hss, add_comm])
  obtain ⟨m, hm⟩ := fix_int σ hstd.1 (θ * sigO σ θ) (by rw [map_mul, hss, mul_comm])
  have hθ2 : θ * θ = algebraMap (𝓞 F) (𝓞 E) t * θ - algebraMap (𝓞 F) (𝓞 E) m := by
    rw [ht, hm]; ring
  have hσθ : sigO σ θ = algebraMap (𝓞 F) (𝓞 E) t - θ := by rw [ht]; ring
  have hinc : ∀ a : 𝓞 F, inclR (F := F) (Fv F v) ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) =
      sc (E := E) v (iO v a) := fun a => inclR_alg' v (a : F)
  have hiθ2 : iθ * iθ = sc (E := E) v (iO v t) * iθ - sc (E := E) v (iO v m) := by
    have e1 := congrArg (fun y : 𝓞 E => inclR (F := F) (Fv F v) (y : E)) hθ2
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, map_mul, map_sub, hinc] at e1
    exact e1
  have hsiθ : sigR (Fv F v) σ iθ = sc (E := E) v (iO v t) - iθ := by
    have e1 := congrArg (fun y : 𝓞 E => inclR (F := F) (Fv F v) (y : E)) hσθ
    simp only [AddSubgroupClass.coe_sub, map_sub, hinc, sigO_coe] at e1
    rw [hiθ, sigR_incl]
    exact e1
  let T0 : v.adicCompletionIntegers F := ⟨iO v t, mem_O_iO v t⟩
  let M0 : v.adicCompletionIntegers F := ⟨iO v m, mem_O_iO v m⟩
  have huniq : ∀ a0 a1 b0 b1 : Fv F v, sc (E := E) v a0 + sc (E := E) v a1 * iθ =
      sc (E := E) v b0 + sc (E := E) v b1 * iθ → a0 = b0 ∧ a1 = b1 := by
    intro a0 a1 b0 b1 h
    have := h2 (a0 - b0) (a1 - b1) (by simp only [sc_eq', map_sub] at h ⊢; linear_combination h)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  choose c0 c1 hc using fun x : OR (E := E) v => h1 (x : Fv F v ⊗[F] E) x.2
  have hco : ∀ (x : OR (E := E) v) (a0 a1 : v.adicCompletionIntegers F),
      (x : Fv F v ⊗[F] E) = sc (E := E) v (a0 : Fv F v) + sc (E := E) v (a1 : Fv F v) * iθ →
      c0 x = a0 ∧ c1 x = a1 := by
    intro x a0 a1 h
    have := huniq _ _ _ _ ((hc x).symm.trans h)
    exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
  let g : 𝓞 F ⧸ v.asIdeal →+* QE (E := E) v := algebraMap _ _
  let θb : QE (E := E) v := Ideal.Quotient.mk (IE (E := E) v) θ
  let ρf : OR (E := E) v → QE (E := E) v := fun x => g (redR v (c0 x)) + g (redR v (c1 x)) * θb
  have hρ : ∀ (x : OR (E := E) v) (a0 a1 : v.adicCompletionIntegers F),
      (x : Fv F v ⊗[F] E) = sc (E := E) v (a0 : Fv F v) + sc (E := E) v (a1 : Fv F v) * iθ →
      ρf x = g (redR v a0) + g (redR v a1) * θb := by
    intro x a0 a1 h
    obtain ⟨e0, e1⟩ := hco x a0 a1 h
    simp only [ρf, e0, e1]
  have hgt : ∀ a : 𝓞 F, g (redR v ⟨iO v a, mem_O_iO v a⟩) =
      Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) a) := by
    intro a
    show algebraMap _ _ (red v (iO v a)) = _
    rw [red_iO, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have hQθ : θb * θb = Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) t) * θb -
      Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) m) := by
    simp only [θb]
    rw [← map_mul, ← map_mul, ← map_sub, hθ2]
  let ρ : OR (E := E) v →+* QE (E := E) v :=
    { toFun := ρf
      map_one' := by
        rw [hρ 1 1 0 (by simp only [sc_eq', OneMemClass.coe_one, ZeroMemClass.coe_zero, map_one, map_zero,
          zero_mul, add_zero])]
        simp
      map_mul' := fun x y => by
        rw [hρ (x * y) (c0 x * c0 y - c1 x * c1 y * M0) (c0 x * c1 y + c1 x * c0 y + c1 x * c1 y * T0) ?_]
        · show _ = ρf x * ρf y
          simp only [ρf, map_add, map_sub, map_mul, T0, M0, hgt]
          linear_combination (-(g (redR v (c1 x)) * g (redR v (c1 y)))) * hQθ
        · show (x : Fv F v ⊗[F] E) * (y : Fv F v ⊗[F] E) = _
          rw [hc x, hc y]
          simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, AddMemClass.coe_add, sc_eq', map_mul, map_sub,
            map_add, T0, M0] at hiθ2 ⊢
          linear_combination (algebraMap (Fv F v) (Fv F v ⊗[F] E) (c1 x) *
            algebraMap (Fv F v) (Fv F v ⊗[F] E) (c1 y)) * hiθ2
      map_zero' := by
        rw [hρ 0 0 0 (by simp only [sc_eq', ZeroMemClass.coe_zero, map_zero, zero_mul, add_zero])]
        simp
      map_add' := fun x y => by
        rw [hρ (x + y) (c0 x + c0 y) (c1 x + c1 y) ?_]
        · show _ = ρf x + ρf y
          simp only [ρf, map_add]
          ring
        · show (x : Fv F v ⊗[F] E) + (y : Fv F v ⊗[F] E) = _
          rw [hc x, hc y]
          simp only [AddMemClass.coe_add, sc_eq', map_add]
          ring }
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨a0, a1, rfl⟩ := h4 q
    obtain ⟨b0, rfl⟩ := redR_surj v a0
    obtain ⟨b1, rfl⟩ := redR_surj v a1
    have m0 : sc (E := E) v (b0 : Fv F v) ∈ OEv (E := E) v := by
      simpa using sc_mul_mem_oEv v b0.2 (Orb.oSub (E := E) v).1
    have m1 : sc (E := E) v (b1 : Fv F v) * iθ ∈ OEv (E := E) v := sc_mul_mem_oEv v b1.2 (Orb.gen_mem v θ)
    exact ⟨⟨_, Orb.oev_add v m0 m1⟩, hρ _ b0 b1 rfl⟩
  · intro x
    have hρx : ρ x = g (redR v (c0 x)) + g (redR v (c1 x)) * θb := rfl
    have hz : ∀ c : v.adicCompletionIntegers F, redR v c = 0 ↔ ∃ d : v.adicCompletionIntegers F,
        (c : Fv F v) = ϖ * d := by
      intro c
      show red v (c : Fv F v) = 0 ↔ _
      rw [red_eq_zero_iff v c.2, ← mem_unifO_iff v hϖ c]
      rfl
    have hϖO : ϖ ∈ v.adicCompletionIntegers F := by
      show Valued.v ϖ ≤ 1
      rw [show Valued.v ϖ = _ from hϖ]
      exact le_of_lt (by decide)
    rw [hρx]
    constructor
    · intro h0
      obtain ⟨z0, z1⟩ := h3 _ _ h0
      obtain ⟨d0, hd0⟩ := (hz _).1 z0
      obtain ⟨d1, hd1⟩ := (hz _).1 z1
      refine ⟨sc (E := E) v (d0 : Fv F v) + sc (E := E) v (d1 : Fv F v) * iθ,
        Orb.oev_add v (by simpa using sc_mul_mem_oEv v d0.2 (Orb.oSub (E := E) v).1)
          (sc_mul_mem_oEv v d1.2 (Orb.gen_mem v θ)), ?_⟩
      rw [hc x, hd0, hd1]
      simp only [sc_eq', map_mul]
      ring
    · rintro ⟨o, ho, hxo⟩
      obtain ⟨d0, d1, hd⟩ := h1 o ho
      have hx' : (x : Fv F v ⊗[F] E) = sc (E := E) v (ϖ * d0) + sc (E := E) v (ϖ * d1) * iθ := by
        rw [hxo, hd]; simp only [sc_eq', map_mul]; ring
      obtain ⟨e0, e1⟩ := huniq _ _ _ _ ((hc x).symm.trans hx')
      rw [(hz _).2 ⟨d0, e0⟩, (hz _).2 ⟨d1, e1⟩]
      simp
  · intro x y hxy
    have hy : (y : Fv F v ⊗[F] E) = sc (E := E) v ((c0 x + c1 x * T0 : v.adicCompletionIntegers F) : Fv F v) +
        sc (E := E) v ((-c1 x : v.adicCompletionIntegers F) : Fv F v) * iθ := by
      rw [hxy, hc x, map_add, map_mul, sigR_sc, sigR_sc, hsiθ]
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul, NegMemClass.coe_neg, sc_eq', map_add, map_mul, map_neg, T0]
      ring
    show ρf y = sigQ σ v (ρf x)
    rw [hρ y _ _ hy]
    simp only [ρf, map_add, map_mul, map_neg, hgt, sigQ_alg]
    have hsq : sigQ σ v θb = Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) t) - θb := by
      simp only [θb]
      rw [sigQ_mk, hσθ, map_sub]
    rw [hsq]
    have hsg : ∀ c, sigQ σ v (g c) = g c := fun c => sigQ_alg σ v c
    simp only [hsg]
    rw [show g (redR v T0) = Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) t) from hgt t]
    ring
end PI.OmLocU.Red
