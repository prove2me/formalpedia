-- Prove2me | solution 1 for GlobalTheory.Jet.kHighest_eq_smul_of_minus_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:02.854557+00:00
-- url     : https://prove2.me/submissions/4d217319-5be5-492d-a303-14ab2b65d6a8

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
import Theorems.hex_24.hex_1b.Thm_GlobalTheory_Jet_form_eq_zero_of_casK
import Theorems.hex_86.hex_61.Thm_GlobalTheory_Jet_thetaA_eq_sum_slice
import Theorems.hex_4b.hex_ec.Thm_GlobalTheory_Jet_thetaA_casK
import Theorems.hex_da.hex_4e.Thm_GlobalTheory_Jet_inner_casK_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_b6.hex_06.Thm_Formalism_REAL_kCasSpan
import Theorems.hex_98.hex_74.Thm_Formalism_REAL_kLow
import Theorems.hex_4d.hex_55.Thm_Formalism_REAL_mem_compactSpan_self
import Theorems.hex_11.hex_e6.Thm_Formalism_REAL_pfilFacts
import Theorems.hex_36.hex_74.Thm_Formalism_REAL_thetaFil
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet
namespace GlobalTheory.Jet
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g : ℝ) (u : V), GlRel E → IsUnitary ε E → KHighest ε E (LamOf ε lam) u → FiniteDimensional ℂ (kSpan ε E u) → (∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b) → 2 * (n : ℝ) < g → (∀ G ∈ Vminus ε E (LamOf ε lam) u, ∑ a, ∑ b, E a b (at1 G a b) = 0) → ∀ x ∈ cyc E u, KHighest ε E (LamOf ε lam) x → ∃ c : ℂ, x = c • u := by
  intro V _ _ n ε E lam g u hE hU hu hfd hgap hg hmin x hx hxk
  have hKU : KUnit ε E := isUnitary_kUnit ε E hU
  have hKR : KRel ε E := glRel_kRel ε E hE
  obtain ⟨hP0, -, -, -, hPcyc, hPex, -⟩ := pfilFacts V n ε E u hE
  obtain ⟨-, hTonto, hTsym⟩ := thetaFil V n ε E u hE
  set c : ℂ := ⟪u, x⟫_ℂ / ⟪u, u⟫_ℂ with hcdef
  set z : V := x - c • u with hzdef
  have huz : ⟪u, z⟫_ℂ = 0 := by
    by_cases h0 : u = 0
    · rw [h0, inner_zero_left]
    have hne : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
    rw [hzdef, inner_sub_right, inner_smul_right, hcdef, div_mul_cancel₀ _ hne, sub_self]
  have hzK : KHighest ε E (LamOf ε lam) z := by
    refine ⟨fun a => ?_, fun a b h1 h2 => ?_⟩
    · rw [hzdef, map_sub, map_smul, hxk.1 a, hu.1 a, smul_sub, smul_comm c]
    · rw [hzdef, map_sub, map_smul, hxk.2 a b h1 h2, hu.2 a b h1 h2, smul_zero, sub_zero]
  have memO : ∀ y : V, y ∈ (ℂ ∙ z)ᗮ ↔ ⟪z, y⟫_ℂ = 0 :=
    fun y => Submodule.mem_orthogonal_singleton_iff_inner_right
  have base : pfil ε E u 0 ≤ (ℂ ∙ z)ᗮ := by
    rw [hP0, (kLow V n ε E (LamOf ε lam) u hKR hu).1, lowSpan]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, memO]
    cases w with
    | nil =>
      rw [ew, Module.End.one_apply]
      exact inner_eq_zero_symm.mp huz
    | cons p w =>
      obtain ⟨h1, h2⟩ := hw p (List.mem_cons_self ..)
      rw [ew, Module.End.mul_apply, ← hKU p.2 p.1 h1.symm, hzK.2 p.2 p.1 h2 h1.symm, inner_zero_left]
  have step : ∀ j, pfil ε E u j ≤ (ℂ ∙ z)ᗮ → pfil ε E u (j + 1) ≤ (ℂ ∙ z)ᗮ := by
    intro j ih
    have hT : ∀ F ∈ arrV0 ε E u (j + 1), ⟪z, thetaA E (j + 1) F⟫_ℂ = 0 := by
      have key := form_eq_zero_of_casK V n ε E lam g u j hE hU hu hfd hgap hg
        ((innerₛₗ ℂ z).comp (thetaA E (j + 1)))
        (by
          intro F hF
          rw [LinearMap.comp_apply, innerₛₗ_apply_apply, map_sub, map_smul, thetaA_casK ε E hE,
            inner_sub_right, inner_smul_right, inner_casK_symm ε E hKU,
            kCasSpan V n ε E (LamOf ε lam) z hKR hzK z (mem_compactSpan_self ε E z),
            inner_smul_left, Complex.conj_ofReal, sub_self])
        (by
          intro F hF s
          rw [LinearMap.comp_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply]
          have h3 := (memO _).mp (ih (hTsym j F hF s))
          rw [inner_sub_right, sub_eq_zero] at h3
          exact h3)
        (by
          intro F hF hsl
          rw [LinearMap.comp_apply, innerₛₗ_apply_apply, thetaA_eq_sum_slice, Finset.sum_eq_zero, inner_zero_right]
          intro α' _
          rw [hmin _ (hsl α'), map_zero])
      intro F hF
      simpa using key F hF
    intro y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp (hTonto j hy)
    obtain ⟨F, hF, rfl⟩ := Submodule.mem_map.mp hy1
    rw [memO, inner_add_right, hT F hF, (memO _).mp (ih hy2), add_zero]
  have hall : ∀ j, pfil ε E u j ≤ (ℂ ∙ z)ᗮ := by
    intro j
    induction j with
    | zero => exact base
    | succ j ih => exact step j ih
  have hucyc : u ∈ cyc E u := hPcyc 0 (by rw [hP0]; exact mem_compactSpan_self ε E u)
  have hzc : z ∈ cyc E u := (cyc E u).sub_mem hx ((cyc E u).smul_mem c hucyc)
  obtain ⟨j, hj⟩ := hPex z hzc
  have hzz : ⟪z, z⟫_ℂ = 0 := (memO z).mp (hall j hj)
  have hz0 : z = 0 := inner_self_eq_zero.mp hzz
  exact ⟨c, sub_eq_zero.mp hz0⟩
end GlobalTheory.Jet
