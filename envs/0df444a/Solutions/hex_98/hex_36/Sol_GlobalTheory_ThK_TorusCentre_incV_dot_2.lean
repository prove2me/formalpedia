-- Prove2me | solution 2 for GlobalTheory.ThK.TorusCentre.incV_dot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:16:24.495945+00:00
-- url     : https://prove2.me/submissions/894aea9a-4a3f-40c7-83ca-eda0ec0a272c

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_f2.hex_1d.Thm_GlobalTheory_ThK_UnipDom_RatCentral_incV_dot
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
theorem _root_.solution {n : ℕ} (a b : Fin n → E) : incV F a ⬝ᵥ incV F b = inclR (F := F) (AF F) (a ⬝ᵥ b) := by
  first
  | exact (GlobalTheory.ThK.UnipDom.RatCentral.incV_dot a b)
  | (intros; exact (GlobalTheory.ThK.UnipDom.RatCentral.incV_dot a b))
  | (apply GlobalTheory.ThK.UnipDom.RatCentral.incV_dot <;> first | assumption | infer_instance)
