-- Prove2me | solution 1 for GlobalTheory.Orb.isProperOrbit_realUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:59.581564+00:00
-- url     : https://prove2.me/submissions/eff26d93-bee1-4c7b-bba3-6d3db5af3a81

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_Orb_isClosed_class_realUJ
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_af.hex_3d.Thm_GlobalTheory_Orb_isProperOrbit_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {m : ℕ} {J : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.Orb
theorem _root_.solution {ε : Fin m → Bool} {g : Formalism.REAL.UJ ε} (hg : IsRegSS (ujMat ε g)) :
    IsProperOrbit (cent g) g :=
  isProperOrbit_of_isClosed (isClosed_class_realUJ hg)
end GlobalTheory.Orb
