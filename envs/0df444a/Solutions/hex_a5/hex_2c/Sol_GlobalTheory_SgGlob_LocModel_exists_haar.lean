-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.exists_haar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:04.263418+00:00
-- url     : https://prove2.me/submissions/98b993be-13e3-4737-8477-97d671f6f301

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_96.hex_48.Thm_GlobalTheory_SgGlob_LocModel_isCompact_int
import Theorems.hex_18.hex_cd.Thm_GlobalTheory_SgGlob_LocModel_isOpen_coord
import Theorems.hex_00.hex_da.Thm_GlobalTheory_SgGlob_LocModel_secondCountable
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
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
theorem solution [MeasurableSpace B] [BorelSpace B] (f : B ≃ₗ[K] K × K) (S : Set B)
    (hS : ∀ x, x ∈ S ↔ (f x).1 ∈ 𝒪[K] ∧ (f x).2 ∈ 𝒪[K]) :
    ∃ μ : Measure B, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ S = 1 := by
  haveI : IsTopologicalAddGroup B := IsModuleTopology.topologicalAddGroup K B
  haveI : ContinuousSMul K B := IsModuleTopology.toContinuousSMul K B
  haveI := secondCountable (K := K)
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f.toLinearMap
  have hg : Continuous f.symm := IsModuleTopology.continuous_of_linearMap f.symm.toLinearMap
  let φ : B ≃ₜ K × K := ⟨f.toEquiv, hf, hg⟩
  haveI : SecondCountableTopology B := φ.secondCountableTopology
  haveI : LocallyCompactSpace B := φ.isOpenEmbedding.locallyCompactSpace
  have hc : IsCompact S := by
    have : S = φ ⁻¹' ((𝒪[K] : Set K) ×ˢ (𝒪[K] : Set K)) := by ext x; exact hS x
    rw [this]
    exact φ.isCompact_preimage.2 (isCompact_int.prod isCompact_int)
  have ho := isOpen_coord f S hS
  let P : TopologicalSpace.PositiveCompacts B := ⟨⟨S, hc⟩, by
    change (interior S).Nonempty
    rw [ho.interior_eq]
    exact ⟨0, (hS 0).2 (by simp)⟩⟩
  exact ⟨Measure.addHaarMeasure P, inferInstance, inferInstance, Measure.addHaarMeasure_self⟩
