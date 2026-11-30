-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.mem_xIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:57.14347+00:00
-- url     : https://prove2.me/submissions/367a4b0d-3f25-48aa-bf09-527a3d20bb1f

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] [Fintype F]
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (M : Submodule R (F → C)) (χ : MulChar F R) (r : R) :
    r ∈ xIdeal M χ ↔ (fun a => algebraMap R C r * algebraMap R C (χ a)) ∈ M := by
  simp only [xIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  have hf : r • (fun a : F => algebraMap R C (χ a)) = fun a => algebraMap R C r * algebraMap R C (χ a) := by
    funext a
    simp [Algebra.smul_def]
  rw [hf]
end PositivityTheory.HtPt.Ri
