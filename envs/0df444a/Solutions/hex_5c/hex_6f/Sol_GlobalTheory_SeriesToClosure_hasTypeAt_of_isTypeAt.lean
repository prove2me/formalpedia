-- Prove2me | solution 1 for GlobalTheory.SeriesToClosure.hasTypeAt_of_isTypeAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:19.336068+00:00
-- url     : https://prove2.me/submissions/4edc1f7a-2bcf-42f1-bcd3-190300c68d6f

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverageStatement
import Definitions.hex_ba.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentityStatement
import Definitions.hex_8c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosedStatement
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_86.hex_d7.Thm_GlobalTheory_LowTypeDetermined_isUnit_gram
import Theorems.hex_5c.hex_3e.Thm_GlobalTheory_PointAtPlaceHom_continuousOn_atTau
import Theorems.hex_5d.hex_84.Thm_GlobalTheory_SeriesToClosure_Expn_summable_term
import Theorems.hex_d6.hex_cb.Thm_GlobalTheory_SeriesToClosure_continuous_conjK
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_SeriesToClosure_exists_gkMap
import Theorems.hex_cb.hex_4b.Thm_GlobalTheory_SeriesToClosure_exists_rank_one
import Theorems.hex_e0.hex_80.Thm_GlobalTheory_SeriesToClosure_mem_kFin_iff
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_SeriesToClosure_moves_avg
import Theorems.hex_0f.hex_f9.Thm_GlobalTheory_SeriesToClosure_res_one
import Theorems.hex_dc.hex_96.Thm_GlobalTheory_SignedParTest_isEnum_unique
import Theorems.hex_9b.hex_9f.Thm_GlobalTheory_T_exists_compactFinite_approxIdentity
import Theorems.hex_4a.hex_fb.Thm_GlobalTheory_TypeSum_K_le_UJ
import Theorems.hex_ca.hex_65.Thm_GlobalTheory_TypeSum_hasTypeAll_iff
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_TypeSum_hasTypeAll_transport
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_TypeSum_one_mem_UJ
import Theorems.hex_69.hex_e3.Thm_GlobalTheory_TypeSum_sigma_one
import Theorems.hex_99.hex_a4.Thm_GlobalTheory_TypeSum_std_of_isDS
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_TypeSum_toMK_mem_K
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesToClosure
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.REAL MeasureTheory GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.PointAtPlaceHom GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
open scoped InnerProductSpace
theorem solution : ∀ {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau) (S : SPar) (φ : GA D V → ℂ),
    GlobalTheory.Published.DiscreteSeriesUpqExists → GlobalTheory.Published.DiscreteSeriesUpqUnique → GlobalTheory.Published.HarishChandraModules →
    GlobalTheory.Published.CasselmanWallach → IsInfFam (D := D) θ → V.SigOK →
    GoodPar V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 S → IsAutFunSm θ V φ →
    IsTypeAt θ V τ S φ → GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.HasTypeAt θ V τ S φ := by
  intro D θ V τ S φ _ _ hHC _ hθ _ hS hφ ⟨H, i1, i2, σ, lam, ε, P, hE, hD, hP, hJ, hx⟩ K hK δ hδ
  haveI : CompleteSpace H := hD.1
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  have hσ : Std ε σ := std_of_isDS hHC hD
  have hlam : Formalism.QuantumDeterminants.IsHCParam lam := by
    obtain ⟨l, e, h1, h2, -⟩ := hS
    rwa [(GlobalTheory.SignedParTest.isEnum_unique hE h1).1]
  have hx' : ∀ x, HasTypeAll (lieSet ε) (UJset ε) σ (res θ V τ P φ x) := fun x =>
    hasTypeAll_transport _ H H _ σ (gramAt D V τ) (Jm ε) P (isUnit_gram hP hJ) hP hJ (LinearIsometryEquiv.refl ℂ H)
      (fun _ _ _ => rfl) (fun g => φ (x * atTau θ V τ g)) (hasTypeAll_iff.2 (hx x))
  choose W hW hc v ℓ C h using hx'
  have hk : Continuous fun k : KG ε => atTau θ V τ (P⁻¹ * toMK k * P) :=
    (continuousOn_atTau hθ V τ).comp_continuous continuous_conjK
      fun k => conj_inv_mem hP hJ (K_le_UJ (toMK_mem_K k))
  obtain ⟨e, he, hap⟩ := GlobalTheory.T.exists_compactFinite_approxIdentity _ ε (GA D V) (fun x k => φ (x * atTau θ V τ (P⁻¹ * toMK k * P)))
    (hφ.cont.comp (continuous_fst.mul (hk.comp continuous_snd))) K hK δ hδ
  obtain ⟨m, a, c, ha, hQ, hA⟩ := exists_rank_one hθ hP hJ hσ he
  choose T hT hTv using fun j => exists_gkMap hθ hP hJ hσ hφ hW hc h (hA j)
  refine ⟨∑ j, T j ⟨a j, mem_kFin_iff.2 (ha j)⟩, Submodule.sum_mem _ fun j _ =>
    (le_sSup (a := LinearMap.range (T j)) ⟨H, _, _, σ, lam, ε, P, T j, hE, hlam, hD, hP, hJ, hT j, rfl⟩ :
      _ ≤ finPartOfType θ V τ S) ⟨_, rfl⟩, fun x hxK => ?_⟩
  have h1 := (moves_avg hθ hP hJ hσ he φ x _ _ _ _ (hW x) (hc x) (h x)).1.2.2.2.2 1 (one_mem_UJ ε)
  simp only [res_one hθ hP, sigma_one hσ.1, hQ, map_sum, map_smul, smul_eq_mul] at h1
  have h2 := h1.unique (hasSum_sum fun j _ => (Expn.summable_term (h x) (c j) (hσ.2.2.1 _ (ha j))).hasSum)
  have h3 := hap x hxK
  have h4 : φ (x * atTau θ V τ (P⁻¹ * toMK (1 : KG ε) * P)) = φ x := res_one hθ hP φ x
  simp only [Finset.sum_apply, hTv]
  rw [← h2, ← h4]
  exact h3
