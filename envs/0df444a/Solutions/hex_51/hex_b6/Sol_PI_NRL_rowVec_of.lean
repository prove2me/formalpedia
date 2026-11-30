-- Prove2me | solution 1 for PI.NRL.rowVec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:45:20.654155+00:00
-- url     : https://prove2.me/submissions/5f33e35c-cfc8-4eb8-a5d0-a06e4d52cfe7

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_b2.hex_a6.Def_Formalism_PeriodIntegrals_NormRepLift
import Definitions.hex_b8.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_IntLatOfUnimod
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_66.hex_49.Thm_PI_NRL_coe_nat
import Theorems.hex_1a.hex_a8.Thm_PI_NRL_e_mem_lam
import Theorems.hex_60.hex_50.Thm_PI_NRL_global_dual
import Theorems.hex_1d.hex_c2.Thm_PI_NRL_intLat_of_unimod
import Theorems.hex_dd.hex_09.Thm_PI_NRL_pre_rowvec
import Theorems.hex_c0.hex_5f.Thm_PI_NRL_trace_fix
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
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (htr : Odd (gS D) ∨ TraceOne D) :
    RowVec D u T' := by
  intro hP F0 Λ hΛ a t
  have hU : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ := hΛ.2.1.2.1
  have hint : IntLat Λ := intLat_of_unimod Λ hU
  have hz : F0.z ∈ Λ := hΛ.2.1.2.2.1.1
  have he : ∀ i, F0.e i ∈ Λ := fun i => e_mem_lam D F0 Λ hΛ i
  have hlocg : ∀ P : HeightOneSpectrum (𝓞 D.host.E), ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal →
      ∀ x ∈ Λ, x ∈ Submodule.span D.host.E (Set.range F0.e) →
        ∃ s : 𝓞 D.host.E, s ∉ P.asIdeal ∧ s • x ∈ Submodule.span (𝓞 D.host.E) (Set.range F0.e) := by
    intro P hg x hx hxE
    haveI := P.isPrime
    obtain ⟨c, _, hc1, hceq⟩ := hΛ.2.1.2.2.2.1 P
    have hxX : x ∈ XLam Λ (lf D F0) := Submodule.mem_inf.mpr ⟨hx, hxE⟩
    have hxl : x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ (lf D F0)) :=
      ⟨1, (Ideal.primeCompl P.asIdeal).one_mem, by simpa using hxX⟩
    rw [hceq] at hxl
    obtain ⟨s, hs, hsx⟩ := hxl
    have hfun : (fun a => c a • (lf D F0).fl.e a) = F0.e := by
      funext a; rw [hc1 hg a, one_smul]
    rw [hfun] at hsx
    exact ⟨s, hs, hsx⟩
  have hdual := fun c => global_dual Λ hU hint F0.e F0.e_indep he ((gS D : ℕ) : 𝓞 D.host.E) hlocg c
  have hcop : Nat.Coprime (Tu D u) (gS D) :=
    (Nat.Coprime.coprime_mul_right_right hP.2.2.2.2.2.2.2.1).symm
  have hTg : ∃ x y : 𝓞 D.host.E, x * ((Tu D u : ℕ) : 𝓞 D.host.E) + y * ((gS D : ℕ) : 𝓞 D.host.E) = 1 := by
    refine ⟨((Nat.gcdA (Tu D u) (gS D) : ℤ) : 𝓞 D.host.E), ((Nat.gcdB (Tu D u) (gS D) : ℤ) : 𝓞 D.host.E), ?_⟩
    have h := Nat.gcd_eq_gcd_ab (Tu D u) (gS D)
    rw [hcop.gcd_eq_one] at h
    have := congrArg (Int.cast : ℤ → 𝓞 D.host.E) h
    push_cast at this
    rw [this]; ring
  obtain ⟨v, hv, hv0, hvc⟩ := pre_rowvec Λ hint (Tu D u) (lf D F0) hz ((gS D : ℕ) : 𝓞 D.host.E)
    hdual hTg a t
  have htr' : (∃ k : ℕ, (((gS D : ℕ) : 𝓞 D.host.E) : D.host.E) = 2 * (k : D.host.E) + 1) ∨
      ∃ ω : 𝓞 D.host.E, (ω : D.host.E) + star (ω : D.host.E) = 1 := by
    rcases htr with ⟨k, hk⟩ | h
    · exact Or.inl ⟨k, by rw [coe_nat, hk]; push_cast; ring⟩
    · exact Or.inr h
  have hframe_e : ∀ i : Fin D.R.rS, frame (lf D F0) (Fin.castSucc i) = F0.e i := by
    intro i; simp [frame, FlagG.fvec]
  obtain ⟨v', hv', l, hl, hZ, hc⟩ := trace_fix Λ hint (frame (lf D F0)) ((gS D : ℕ) : 𝓞 D.host.E) htr'
    {c | c ≤ Fin.castSucc a} t v hv
    (by
      intro c hc
      have hcl : c ≠ Fin.last _ := fun h => by
        rw [h] at hc; exact absurd hc (not_le.mpr (Fin.castSucc_lt_last a))
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hcl
      rw [hframe_e]
      exact hv0 i (Fin.castSucc_le_castSucc_iff.mp hc))
    (fun c hc => hvc c (not_le.mp hc))
  refine ⟨v', hv', l, hl, fun i hi => ?_, fun c hc' => hc c (not_le.mpr hc')⟩
  rw [← hframe_e]
  exact hZ _ (Fin.castSucc_le_castSucc_iff.mpr hi)
end PI.NRL
