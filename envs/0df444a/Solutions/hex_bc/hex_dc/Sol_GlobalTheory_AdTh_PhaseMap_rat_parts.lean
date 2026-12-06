-- Prove2me | solution 1 for GlobalTheory.AdTh.PhaseMap.rat_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:18.357986+00:00
-- url     : https://prove2.me/submissions/f45fb60b-7bd6-403f-b21e-b3f3193523eb

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_06.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSourceStatement
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasis
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfIntertwinesUpToScalar
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuum
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorNeZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_77.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionFirst
import Theorems.hex_be.hex_23.Thm_GlobalTheory_AdTh_PhaseMap_IsLt_injective
import Theorems.hex_79.hex_1b.Thm_GlobalTheory_AdTh_PhaseMap_compAt_unitary
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_42.hex_2d.Thm_GlobalTheory_FiniteFock_compAt_mt_of_finite
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_7a.hex_44.Thm_GlobalTheory_Ker_ONBasis_compAt_unitary
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c5.hex_fe.Thm_GlobalTheory_PointAtPlace_tauE_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8a.hex_47.Thm_GlobalTheory_RealWeil_compAt_unitary
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SmoothForms_RealPts_tauE_cm
import Theorems.hex_71.hex_8b.Thm_GlobalTheory_StdRat_tauE_cm
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.PhaseMap
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
namespace GlobalTheory.AdTh.PhaseMap
theorem _root_.solution (hθ : IsInfFam θ) (h : V.gram = 1) (γ : GQ V) :
    ∃ (γE : GL (Fin V.rank) D.host.E) (a k : GA D V), Bridge.IsRatMat V γ γE ∧ a ∈ GinfC V ∧ k ∈ GfC V ∧ (γ : GA D V) = a * k ∧
      γE.valᴴ * γE.val = 1 ∧
      ∀ t i j, (compAt θ t (Formalism.L2.Theta.mt V a))⁻¹ i j = conj (tauE D t (γE.val j i)) := by
  obtain ⟨γE, hγ⟩ : ∃ γE, Bridge.IsRatMat V γ γE := by
    obtain ⟨x, hx⟩ := γ
    obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    exact ⟨y, hy.symm⟩
  obtain ⟨a, ha, k, hk, e⟩ := (GlobalTheory.UnitarySplit.real_finite_split D V).1 γ
  have h1 : ∀ t, compAt θ t (Formalism.L2.Theta.mt V a) = γE.val.map (tauE D t) := fun t => by
    have h2 : compAt θ t (Formalism.L2.Theta.mt V (a * k)) =
        compAt θ t (Formalism.L2.Theta.mt V a) * compAt θ t (Formalism.L2.Theta.mt V k) :=
      Matrix.map_mul (L := Formalism.L2.Theta.mt V a) (M := Formalism.L2.Theta.mt V k) (f := (θ t).comp (infPart D))
    rw [GlobalTheory.FiniteFock.compAt_mt_of_finite θ t hk, Matrix.mul_one, ← e] at h2
    rw [← h2, Formalism.L2.Theta.mt, hγ]
    ext i j
    exact (hθ t).1 _
  refine ⟨γE, a, k, hγ, ha, hk, e, ?_, fun t i j => ?_⟩
  · have := D.host.isCMField_hostE
    obtain ⟨σ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
    obtain ⟨t⟩ : Nonempty D.what₂.Tau := by
      by_cases hσ : ∃ τ, tauE D τ = σ
      · exact ⟨hσ.choose⟩
      · exact ⟨(not_not.1 ((GlobalTheory.SmoothForms.RealPts.tauE_cm D σ).not_left.1 hσ |> not_not.2)).choose⟩
    have h3 := compAt_unitary hθ h a t
    rw [h1] at h3
    refine Matrix.ext fun i j => (tauE D t).injective ?_
    have h4 := congrFun (congrFun h3 i) j
    rw [Matrix.mul_apply] at h4 ⊢
    rw [map_sum, Matrix.one_apply, apply_ite (tauE D t), map_one, map_zero, ← Matrix.one_apply, ← h4]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    congr 1
    exact IsCMField.complexEmbedding_complexConj D.host.E _ _
  · rw [Matrix.inv_eq_left_inv (compAt_unitary hθ h a t), h1]
    rfl
end GlobalTheory.AdTh.PhaseMap
