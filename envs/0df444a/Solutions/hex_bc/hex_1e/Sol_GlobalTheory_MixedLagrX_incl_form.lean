-- Prove2me | solution 1 for GlobalTheory.MixedLagrX.incl_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:17.180528+00:00
-- url     : https://prove2.me/submissions/1ce62fdf-47f6-4252-8932-9e6cc7045c8f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_dd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCardStatement
import Definitions.hex_ed.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSigStatement
import Definitions.hex_bc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinatesStatement
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
import Theorems.hex_e8.hex_38.Thm_GlobalTheory_MixedLagrX_incV_map_cA
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_MixedLagrX_incM_mulVec
import Theorems.hex_fc.hex_44.Thm_GlobalTheory_MixedLagrX_incV_dot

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
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrX
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.MixedLagrX
theorem _root_.solution {m : ℕ} (J : Matrix (Fin m) (Fin m) E) (a b : Fin m → E) :
    incV F a ⬝ᵥ incM F J *ᵥ (fun i => cA σ (incV F b i)) = inclR (F := F) (AF F) (form σ J a b) := by
  rw [incV_map_cA, incM_mulVec, incV_dot]; rfl
end GlobalTheory.MixedLagrX
