-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:53.302946+00:00
-- url     : https://prove2.me/submissions/01b05dce-9e2e-4c9d-818b-efe34786170b

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
namespace GlobalTheory.Mem.Dil
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P :=
  HeightOneSpectrum.ext (Ideal.ext fun x => by rw [mem_conjP, mem_conjP, cO_cO])
end GlobalTheory.Mem.Dil
