-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.incM_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:55:58.739482+00:00
-- url     : https://prove2.me/submissions/a76ec17d-595e-4340-869f-fc0869db1968

import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField E]
theorem solution {a b : Type} (A : Matrix a b E) : (incM F A).map (cA σ) = incM F (A.map σ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
