-- Prove2me | solution 1 for PositivityTheory.KCo.slice_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:43.605431+00:00
-- url     : https://prove2.me/submissions/b8c18a44-6184-4f1b-b0cb-144f073448d0

import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
import Theorems.hex_9d.hex_83.Thm_PositivityTheory_KCo_at_eq
import Theorems.hex_05.hex_b2.Thm_PositivityTheory_KCo_at_co
import Theorems.hex_43.hex_fc.Thm_PositivityTheory_KCo_rho_apply
import Theorems.hex_bb.hex_6e.Thm_PositivityTheory_KCo_repl_add
import Theorems.hex_a5.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_piK_repl
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_rho_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  GlobalTheory.CompanionTheory.Ar.RT.Move GlobalTheory.LatVac
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} (M : Model σ X W)
namespace PositivityTheory.KCo
theorem _root_.solution (ψ : AddChar (AF F) ℂ) {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evFin F v) u)
    (Ψ : (Fin n × Fin d → AF F) → ℂ) (z : Fin n × Fin d → AF F) :
    (fun y => M.co.rho ψ u Ψ (repl v z y)) = locRho M ψ v u fun y => Ψ (repl v z y) := by
  funext y
  rw [rho_apply M ψ hu, piK_repl, locRho]
  have e : repl v z y + (M.co.e u).1 = repl v z (y + fun i => evFin F v ((M.co.e u).1 i)) := by
    rw [← repl_add]
    exact congrArg (repl v z y + ·) (funext fun i => at_eq (at_co M hu i).1)
  rw [e]
end PositivityTheory.KCo
