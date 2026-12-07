-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SiegelND.PiCovol.map_eq_of_isFD
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:19:08.42271+00:00
-- url     : https://prove2.me/submissions/e5ab785f-9132-4209-9a01-21af28468c3f

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ee.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneInvariantUnderMatrix
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.PiCovol
theorem solution {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (P : Measure V) [P.IsAddHaarMeasure] (G : AddSubgroup V) [Countable G] {D : Set V}
    (hD : IsAddFundamentalDomain G D P) (h0 : P D ≠ 0) (h1 : P D ≠ ⊤) (e : V ≃ₜ+ V)
    (hG : ∀ v ∈ G, e.symm v ∈ G) (hG' : ∀ v ∈ G, e v ∈ G) : P.map e = P := by
  have hsm := MeasureTheory.addEquivAddHaarChar_smul_map P e
  have hc0 : (MeasureTheory.addEquivAddHaarChar e : ENNReal) ≠ 0 := by
    simpa using (MeasureTheory.addEquivAddHaarChar_pos e).ne'
  have hac : P.map e ≪ P := by
    have h2 : P.map e ≪ (MeasureTheory.addEquivAddHaarChar e : ENNReal) • P.map e :=
      MeasureTheory.Measure.absolutelyContinuous_smul hc0
    have h3 : (MeasureTheory.addEquivAddHaarChar e : ENNReal) • P.map e = P := by
      rw [← ENNReal.smul_def]; exact hsm
    rwa [h3] at h2
  have hqmp : MeasureTheory.Measure.QuasiMeasurePreserving e P P := ⟨e.continuous.measurable, hac⟩
  have hD' : IsAddFundamentalDomain G (e ⁻¹' D) P := by
    refine hD.preimage_of_equiv hqmp (e := fun g : G => (⟨e.symm g, hG _ g.2⟩ : G)) ⟨?_, ?_⟩ ?_
    · intro a b hab
      apply Subtype.ext
      have := congrArg (fun x : G => (x : V)) hab
      simpa using this
    · intro h
      exact ⟨⟨e h, hG' _ h.2⟩, by ext; simp⟩
    · intro g x
      show e ((e.symm g : V) + x) = (g : V) + e x
      rw [_root_.map_add]; simp
  have hmeq : P (e ⁻¹' D) = P D := hD'.measure_eq hD
  have hpre := MeasureTheory.addEquivAddHaarChar_smul_preimage P (X := D) e
  rw [hmeq] at hpre
  have hc1 : MeasureTheory.addEquivAddHaarChar e = 1 := by
    have : (MeasureTheory.addEquivAddHaarChar e : ENNReal) * P D = 1 * P D := by
      rw [_root_.one_mul]; simpa [ENNReal.smul_def] using hpre
    have := (ENNReal.mul_left_inj h0 h1).mp this
    exact_mod_cast this
  rw [hc1, _root_.one_smul] at hsm
  exact hsm
