-- Prove2me | solution 2 for GlobalTheory.TypeStep.exists_haar_parJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:14.038137+00:00
-- url     : https://prove2.me/submissions/8664697f-a9d9-4733-8570-84c7eb64e089

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_04.hex_29.Thm_GlobalTheory_TypeStep_one_mem_parJ
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_TypeStep_isCompact_GLint
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_T_isOpen_isCompact_parahoric_GL_completion
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.TypeStep
theorem _root_.solution (P : HeightOneSpectrum (𝓞 L)) (r c : ℕ) :
    letI : MeasurableSpace (P.adicCompletion L) := borel _
    ∃ μ : Measure (GL (Fin (r + c)) (P.adicCompletion L)), μ.IsMulLeftInvariant ∧
      μ (parJ (OP P) (piP P : P.adicCompletion L) r c) = 1 ∧ μ (GLint (OP P) (r + c)) < ⊤ := by
  letI : MeasurableSpace (P.adicCompletion L) := borel _
  letI := GlobalTheory.LocalData.complRel P
  haveI := GlobalTheory.LocalData.isLocalField P
  obtain ⟨ho, hc⟩ := GlobalTheory.T.isOpen_isCompact_parahoric_GL_completion L P r c
  let K₀ : TopologicalSpace.PositiveCompacts (GL (Fin (r + c)) (P.adicCompletion L)) :=
    ⟨⟨_, hc⟩, by
      rw [ho.interior_eq]
      exact ⟨1, one_mem_parJ P r c⟩⟩
  refine ⟨Measure.haarMeasure K₀, inferInstance, Measure.haarMeasure_self, ?_⟩
  exact (isCompact_GLint P _).measure_lt_top
end GlobalTheory.TypeStep
