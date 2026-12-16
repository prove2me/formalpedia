-- Prove2me | solution 1 for GlobalTheory.ExpandDenomUniform.L4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:09.422553+00:00
-- url     : https://prove2.me/submissions/02c5b159-5399-4239-8292-737a66f64b46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairRankOneTraceStatement
import Definitions.hex_94.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterKernelIntegralTraceStatement
import Definitions.hex_09.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDualLatticeDenominatorStatement
import Definitions.hex_e6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelRankOneBoundedDenominatorStatement
import Definitions.hex_4c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatCongruenceLevelStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_3e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExists
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_79.hex_37.Thm_GlobalTheory_T_hermitian_dual_lattice_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ExpandDenomUniform
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ExpandDenomUniform
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : J.det ≠ 0) (c : E) (hc : c ≠ 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ξ : Fin n → E, (∀ β : Fin n → 𝓞 E, ∃ z : ℤ, Algebra.trace ℚ E (c * form σ J ξ (fun i => (β i : E))) = z) →
      ∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o :=
  GlobalTheory.T.hermitian_dual_lattice_denominator σ J hJ c hc
end GlobalTheory.ExpandDenomUniform
