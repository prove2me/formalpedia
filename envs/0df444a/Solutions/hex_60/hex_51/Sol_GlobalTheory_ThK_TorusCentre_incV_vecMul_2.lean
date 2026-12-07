-- Prove2me | solution 2 for GlobalTheory.ThK.TorusCentre.incV_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:41:47.496132+00:00
-- url     : https://prove2.me/submissions/80b552e4-505d-4c7e-9f3c-95ae4f23d3b9

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_ba.hex_72.Thm_GlobalTheory_PlaneProj_incV_vecMul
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) (v : Fin m → E) : incV F v ᵥ* incM F A = incV F (v ᵥ* A) := by
  first
  | exact (GlobalTheory.PlaneProj.incV_vecMul v A)
  | (intros; exact (GlobalTheory.PlaneProj.incV_vecMul v A))
  | (apply GlobalTheory.PlaneProj.incV_vecMul <;> first | assumption | infer_instance)
