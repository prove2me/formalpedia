-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MahlerAdelic.mahlerC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:50.853513+00:00
-- url     : https://prove2.me/submissions/ecedadbd-82e6-405f-a6ca-347a2b71973c

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_7e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityFinitePlaces
import Definitions.hex_8d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeterminantMonotonicity
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityInfinitePlaces
import Definitions.hex_a2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundFinitePlaces
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundInfinitePlaces
import Definitions.hex_a3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplit
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Theorems.hex_b4.hex_85.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_tinv
import Theorems.hex_58.hex_bd.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_continuous_tinv
import Theorems.hex_19.hex_9d.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_ratGL
import Theorems.hex_ba.hex_f7.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_deg_top
import Theorems.hex_06.hex_02.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_deg_line
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_splitCentre_comm
import Theorems.hex_c8.hex_0a.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_height_splitCentre_mul
import Theorems.hex_6c.hex_34.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_log_module_tinv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_14.hex_f9.Thm_GlobalTheory_CompanionTheory_SplitHomeo_continuous_splitCentre
import Theorems.hex_9e.hex_1e.Thm_GlobalTheory_CompanionTheory_SplitHomeo_splitCentre_neg_mul_mem
import Theorems.hex_27.hex_1b.Thm_GlobalTheory_CompanionTheory_SplitHomeo_splitCentre_neg_mul_self
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1f.hex_8a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_forall_of_pos_le_height
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MahlerAdelic
namespace GlobalTheory.CompanionTheory.MahlerAdelic
theorem _root_.solution : MahlerC := by
  intro E _ _ _ n c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨{1}, isCompact_singleton, fun x _ _ => ⟨1, one_mem _, 1, rfl, Units.ext (Subsingleton.elim _ _)⟩⟩
  have hd0 : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C₀, hC₀, hcov⟩ := Reduction.exists_isCompact_forall_of_pos_le_height (K := E) (n := n)
    (Real.exp_pos (-(Module.finrank ℚ E * |c|) - c))
  have hS : IsCompact (splitCentre E n '' Set.Icc (-|c|) |c|) :=
    isCompact_Icc.image GlobalTheory.CompanionTheory.SplitHomeo.continuous_splitCentre
  have hC₁ : IsCompact ((fun p : GA E n × GA E n => p.1 * p.2) '' ((splitCentre E n '' Set.Icc (-|c|) |c|) ×ˢ C₀)) :=
    (hS.prod hC₀).image continuous_mul
  refine ⟨tinv (Ad E) n '' _, hC₁.image continuous_tinv, fun x hl ht => ?_⟩
  set y : GA E n := tinv (Ad E) n x with hy
  set t : ℝ := GlobalTheory.CompanionTheory.SplitHomeo.splitDeg E n y with htdef
  have hdeg : Real.log (IdeleGroup.ideleModule E (AdelicGLn.det E n y)) = -deg x ⊤ := by
    rw [hy, log_module_tinv, deg_top]
  have hnd : (1 : ℝ) ≤ n * Module.finrank ℚ E := by nlinarith
  have htd : (n * Module.finrank ℚ E : ℝ) * t = -deg x ⊤ := by
    rw [htdef, GlobalTheory.CompanionTheory.SplitHomeo.splitDeg, hdeg]
    field_simp
  have hab : |t| ≤ |c| := by
    have h1 : (n * Module.finrank ℚ E : ℝ) * |t| = |deg x ⊤| := by
      rw [← abs_neg (deg x ⊤), ← htd, abs_mul, abs_of_pos (by linarith : (0:ℝ) < n * Module.finrank ℚ E)]
    have h2 : |deg x ⊤| ≤ |c| := ht.trans (le_abs_self c)
    nlinarith [abs_nonneg t]
  have hg := GlobalTheory.CompanionTheory.SplitHomeo.splitCentre_neg_mul_mem hn y
  have hh : ∀ m : Fin n → E, m ≠ 0 → Real.exp (-(Module.finrank ℚ E * |c|) - c) ≤
      Reduction.height (splitCentre E n (-t) * y) m := by
    intro m hm
    rw [height_splitCentre_mul _ _ hm]
    have hW : Module.finrank E (Submodule.span E {m}) = 1 := finrank_span_singleton hm
    obtain ⟨hpos, hdl⟩ := deg_line x hm
    have hl' := hl _ hW
    rw [hdl] at hl'
    have h3 : Real.exp (-c) ≤ Reduction.height y m := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(Module.finrank ℚ E * |c|)) ≤ Real.exp (Module.finrank ℚ E * -t) := by
      refine Real.exp_le_exp.2 ?_
      have := neg_abs_le t
      have := le_abs_self t
      nlinarith
    calc Real.exp (-(Module.finrank ℚ E * |c|) - c) = Real.exp (-(Module.finrank ℚ E * |c|)) * Real.exp (-c) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := mul_le_mul h4 h3 (Real.exp_pos _).le (Real.exp_pos _).le
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, hgk⟩ := hcov _ hg hh
  have hyk : y = AdelicGLn.diagonal E n γ * (splitCentre E n t * k) := by
    have h1 := GlobalTheory.CompanionTheory.SplitHomeo.splitCentre_neg_mul_self (-t) y
    rw [neg_neg] at h1
    rw [← mul_assoc, ← splitCentre_comm, mul_assoc]
    have hgk' : AdelicGLn.diagonal E n γ * k = splitCentre E n (-t) * y := hgk
    change _ = splitCentre E n t * (AdelicGLn.diagonal E n γ * k)
    rw [hgk', h1]
  refine ⟨tinv (Ad E) n (AdelicGLn.diagonal E n γ), ⟨tinv E n γ, (tinv_ratGL γ).symm⟩,
    tinv (Ad E) n (splitCentre E n t * k), ⟨_, ⟨(splitCentre E n t, k), ⟨⟨t, abs_le.1 hab, rfl⟩, hk⟩, rfl⟩, rfl⟩, ?_⟩
  change tinv (Ad E) n (AdelicGLn.diagonal E n γ) * tinv (Ad E) n (splitCentre E n t * k) = x
  rw [← map_mul, ← hyk, hy, tinv_tinv]
end GlobalTheory.CompanionTheory.MahlerAdelic
