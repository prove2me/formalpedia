-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.mem_afLatT_of_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:20.597972+00:00
-- url     : https://prove2.me/submissions/a318704a-2185-4384-8cef-91763e0cefee

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_47.hex_1a.Thm_PositivityTheory_HtPt_Rb_mem_afLatT
import Theorems.hex_43.hex_4c.Thm_PositivityTheory_HtPt_Rb_Phi_mem_pFun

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
variable {p f n : ℕ} {b : Module.Basis (Fin n) F N} {σ : MulChar F R}
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (hinj : Function.Injective (algebraMap R C)) (M : Submodule R (N → C))
    (l : Fin n × Fin f → R) (hl : ∀ j, l j ∈ Ideal.span {(p : R)}) : l ∈ afLatT p f b σ M :=
  mem_afLatT.2 (Submodule.mem_sup_right (Phi_mem_pFun hinj l hl))
end PositivityTheory.HtPt.Rb
