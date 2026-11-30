-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.ext_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:49.767493+00:00
-- url     : https://prove2.me/submissions/a82a9143-4d9b-4703-8e62-97b8c7001cbf

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_44.hex_c6.Thm_Formalism_MainNotions_G_CountingStatementReduction_mem_hwK
import Theorems.hex_f8.hex_ba.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_vector_own_isotypic_highest
import Theorems.hex_0c.hex_50.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_vector_other_isotypic_in_lowering_image
import Theorems.hex_91.hex_86.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_mem
import Theorems.hex_a8.hex_ba.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_same
import Theorems.hex_ee.hex_a9.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_other
import Theorems.hex_b3.hex_9e.Thm_Formalism_MainNotions_G_CountingStatementReduction_wt_split
import Theorems.hex_a3.hex_ef.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_stable
import Theorems.hex_75.hex_59.Thm_Formalism_MainNotions_G_CountingStatementReduction_wt_orth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f9.hex_bf.Thm_Formalism_MainNotions_G_GLWeightTheory_contravariant_orthogonality_holds
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_de.hex_8e.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_commutes
import Theorems.hex_6b.hex_2a.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_selfAdjoint
import Theorems.hex_9a.hex_a4.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_stable_commuting
import Theorems.hex_23.hex_67.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_stable_gl_operator
import Theorems.hex_53.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diagonal_rep
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {r n : ℕ} (E : GLOps r K V) (φ : Fin n → Fin r) (hE : IsGLRep E)
    (hE' : IsGLRep (fun a b => E (φ a) (φ b) : GLOps n K V))
    (hT' : (⨆ mu : Fin n → ℤ, isoSub (fun a b => E (φ a) (φ b) : GLOps n K V) mu) = ⊤)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ a b x y, B (E a b x) y = B x (E b a y))
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (la : Fin r → ℤ) (e' : Module.End K V)
    (he' : IsIsoProjSet (fun a b => E (φ a) (φ b) : GLOps n K V) {la ∘ φ} e') :
    ∃ P : Module.End K V, P * P = P ∧
      LinearMap.range P = weightSp E la ⊓ hwK (fun a b => E (φ a) (φ b) : GLOps n K V) ∧
      LinearMap.ker P ⊓ weightSp E la = lowIm (fun a b => E (φ a) (φ b) : GLOps n K V) ⊓ weightSp E la ∧
      (∀ F ∈ weightSp E la, ∀ G ∈ weightSp E la, B (P F) G = B F (P G)) ∧
      ∀ F ∈ weightSp E la, P F = e' F := by
  set E' : GLOps n K V := fun a b => E (φ a) (φ b) with hE'def
  set la' : Fin n → ℤ := la ∘ φ with hla'
  have hiso : IsIsoProj E' la' e' :=
    ⟨fun x hx => he'.1 la' rfl x hx, fun mu hmu x hx => he'.2 mu (by simpa using hmu) x hx⟩
  have hB' : ∀ a b x y, B (E' a b x) y = B x (E' b a y) := fun a b x y => hB (φ a) (φ b) x y
  have hadj : ∀ x y, B (e' x) y = B x (e' y) :=
    isotypic_projector_selfAdjoint E' hT' la' e' hiso B (contravariant_orthogonality_holds K V n E' hE' B hB')

  have hdiag : ∀ c mu, ∀ x ∈ isoSub E' mu, E c c x ∈ isoSub E' mu := by
    intro c mu x hx
    by_cases hc : ∃ a, φ a = c
    · obtain ⟨a, rfl⟩ := hc
      exact isotypic_stable_gl_operator E' mu a a x hx
    · refine isotypic_stable_commuting E' (E c c) ?_ mu x hx
      intro a b
      have h := hE.1 c c (φ a) (φ b)
      rw [if_neg (fun h : c = φ a => hc ⟨a, h.symm⟩), if_neg (fun h : φ b = c => hc ⟨b, h⟩), sub_zero,
        sub_eq_zero] at h
      exact h
  have hcd : ∀ c x, e' (E c c x) = E c c (e' x) := fun c x =>
    congrArg (fun f : Module.End K V => f x) (isotypic_projector_commutes E' hT' la' e' hiso (E c c) (hdiag c))
  have hewt : ∀ ν, ∀ x ∈ weightSp E ν, e' x ∈ weightSp E ν := by
    intro ν x hx
    rw [mem_weightSpace_iff_diagonal_rep] at hx ⊢
    intro c
    rw [← hcd, hx c, map_smul]
  have heoth : ∀ x ∈ (⨆ (ν : Fin r → ℤ) (_ : ν ≠ la), weightSp E ν),
      e' x ∈ ⨆ (ν : Fin r → ℤ) (_ : ν ≠ la), weightSp E ν := by
    have : (⨆ (ν : Fin r → ℤ) (_ : ν ≠ la), weightSp E ν) ≤
        (⨆ (ν : Fin r → ℤ) (_ : ν ≠ la), weightSp E ν).comap e' :=
      iSup₂_le fun ν hν x hx => Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν (hewt ν x hx))
    exact fun x hx => this hx
  have hcomm : ∀ x, e' (wtProj hE la x) = wtProj hE la (e' x) := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := wt_split hE la x
    have h1 : wtProj hE la (a + b) = a := by
      rw [map_add, wtProj_same hE la ha, wtProj_other hE la hb, add_zero]
    have h2 : wtProj hE la (e' (a + b)) = e' a := by
      rw [map_add, map_add, wtProj_same hE la (hewt la a ha), wtProj_other hE la (heoth b hb), add_zero]
    rw [h1, h2]
  have hran : ∀ y, e' y ∈ isoSub E' la' := by
    intro y
    have hy : y ∈ (⨆ mu : Fin n → ℤ, isoSub E' mu) := by rw [hT']; trivial
    induction hy using Submodule.iSup_induction' with
    | mem mu y hy =>
      by_cases h : mu = la'
      · subst h; rw [hiso.1 y hy]; exact hy
      · rw [hiso.2 mu h y hy]; exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  have hwt' : ∀ x ∈ weightSp E la, x ∈ weightSp E' la' := by
    intro x hx
    rw [mem_weightSpace_iff_diagonal_rep] at hx ⊢
    intro a
    exact hx (φ a)
  have hPwt : ∀ x ∈ weightSp E la, (e' * wtProj hE la) x = e' x := by
    intro x hx
    rw [Module.End.mul_apply, wtProj_same hE la hx]
  have hmem : ∀ x, (e' * wtProj hE la) x ∈ weightSp E la ⊓ hwK E' := by
    intro x
    have h1 : (e' * wtProj hE la) x ∈ weightSp E la := hewt la _ (wtProj_mem hE la x)
    exact ⟨h1, weight_vector_own_isotypic_highest hE' (hran _) (hwt' _ h1)⟩
  have hfix : ∀ x ∈ weightSp E la ⊓ hwK E', (e' * wtProj hE la) x = x := by
    intro x hx
    rw [hPwt x hx.1]
    by_cases h0 : x = 0
    · rw [h0, map_zero]
    · exact hiso.1 x (Submodule.subset_span
        ⟨1, (Umon E').one_mem, x, ⟨h0, hwt' x hx.1, (mem_hwK E' x).1 hx.2⟩, rfl⟩)

  have hoth : ∀ y, y - e' y ∈ ⨆ (mu : Fin n → ℤ) (_ : mu ≠ la'), isoSub E' mu := by
    intro y
    have hy : y ∈ (⨆ mu : Fin n → ℤ, isoSub E' mu) := by rw [hT']; trivial
    induction hy using Submodule.iSup_induction' with
    | mem mu y hy =>
      by_cases h : mu = la'
      · subst h; rw [hiso.1 y hy, sub_self]; exact Submodule.zero_mem _
      · rw [hiso.2 mu h y hy, sub_zero]
        exact Submodule.mem_iSup_of_mem mu (Submodule.mem_iSup_of_mem h hy)
    | zero => simp
    | add y z _ _ hy hz =>
      have : y + z - e' (y + z) = (y - e' y) + (z - e' z) := by rw [map_add]; abel
      rw [this]; exact Submodule.add_mem _ hy hz
  have hlow : (⨆ (mu : Fin n → ℤ) (_ : mu ≠ la'), isoSub E' mu) ≤ (lowIm E').comap (wtProj hE' la') := by
    refine iSup₂_le fun mu hmu x hx => ?_
    rw [Submodule.mem_comap]
    exact weight_vector_other_isotypic_in_lowering_image hE' (Ne.symm hmu)
      (wtProj_stable hE' la' (isoSub E' mu) (fun a y hy => isotypic_stable_gl_operator E' mu a a y hy) hx)
      (wtProj_mem hE' la' x)
  refine ⟨e' * wtProj hE la, ?_, ?_, ?_, ?_, hPwt⟩
  · ext x
    rw [Module.End.mul_apply (e' * wtProj hE la)]
    exact hfix _ (hmem x)
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hmem x
    · intro x hx
      exact ⟨x, hfix x hx⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨?_, hx2⟩
      rw [LinearMap.mem_ker, hPwt x hx2] at hx1
      have h1 := hoth x
      rw [hx1, sub_zero] at h1
      have h2 := hlow h1
      rwa [Submodule.mem_comap, wtProj_same hE' la' (hwt' x hx2)] at h2
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨?_, hx2⟩
      rw [LinearMap.mem_ker, hPwt x hx2]
      refine hnd _ fun y => ?_
      rw [hadj]

      have hpr : ∀ z, B x z = B x (wtProj hE la z) := by
        intro z
        obtain ⟨a, ha, b, hb, rfl⟩ := wt_split hE la z
        have hb0 : B x b = 0 := by
          have : (⨆ (ν : Fin r → ℤ) (_ : ν ≠ la), weightSp E ν) ≤ LinearMap.ker (B x) :=
            iSup₂_le fun ν hν z hz => wt_orth B hB hν hx2 hz
          exact this hb
        have h1 : wtProj hE la (a + b) = a := by
          rw [map_add, wtProj_same hE la ha, wtProj_other hE la hb, add_zero]
        rw [h1, map_add, hb0, add_zero]
      rw [hpr, ← hcomm]
      have hh : e' (wtProj hE la y) ∈ hwK E' := (hmem y).2
      have : lowIm E' ≤ LinearMap.ker (B.flip (e' (wtProj hE la y))) := by
        refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
        rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.flip_apply, hB', (mem_hwK E' _).1 hh b a hab, map_zero]
      exact this hx1
  · intro F hF G hG
    rw [hPwt F hF, hPwt G hG]
    exact hadj F G
end Formalism.MainNotions.G.CountingStatementReduction
