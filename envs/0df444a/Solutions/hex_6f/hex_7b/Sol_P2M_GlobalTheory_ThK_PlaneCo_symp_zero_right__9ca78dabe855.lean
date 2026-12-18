-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_PlaneCo_symp_zero_right__9ca78dabe855
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:04:36.099342+00:00
-- url     : https://prove2.me/submissions/abd9b0eb-8a9a-4b7e-8386-aee48dc0418b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
import Theorems.hex_77.hex_33.Thm_P2M_GlobalTheory_ThK_PlaneCo_symp_add_right__35222553076d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]
namespace GlobalTheory.ThK.PlaneCo
theorem _root_.solution (ξ : S) (JA : Matrix α α S) (JB : Matrix β β S) (x : Matrix α β S) :
    symp c ξ JA JB x 0 = 0 := by
  have h := symp_add_right' c ξ JA JB x 0 0
  rw [add_zero] at h
  linear_combination -h
end GlobalTheory.ThK.PlaneCo
