-- Prove2me | solution 1 for GlobalTheory.ThK.IsoCoset.incV_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:45.248576+00:00
-- url     : https://prove2.me/submissions/5656b8c4-ad0d-4a72-a4c2-04a16defc199

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrization
import Theorems.hex_f6.hex_ae.Thm_GlobalTheory_ThK_IsoCoset_incl_inj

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoCoset
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]
namespace GlobalTheory.ThK.IsoCoset
theorem _root_.solution {x y : Fin n → E} (h : incV F x = incV F y) : x = y :=
  funext fun i => incl_inj (F := F) (congrFun h i)
end GlobalTheory.ThK.IsoCoset
