-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_PlaneCo_symp_zero_left__a857db1dada0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:51:12.801047+00:00
-- url     : https://prove2.me/submissions/9c544a22-1528-476b-9af3-edbe854d1231

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
import Theorems.hex_c3.hex_ae.Thm_P2M_GlobalTheory_ThK_PlaneCo_symp_add_left__a3521768f481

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
theorem _root_.solution (ξ : S) (JA : Matrix α α S) (JB : Matrix β β S) (y : Matrix α β S) :
    symp c ξ JA JB 0 y = 0 := by
  have h := symp_add_left' c ξ JA JB 0 0 y
  rw [add_zero] at h
  linear_combination -h
end GlobalTheory.ThK.PlaneCo
