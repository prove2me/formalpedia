-- Prove2me | solution 1 for GlobalTheory.SBRestrProd.finite_mulSupport_locInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:23:14.310478+00:00
-- url     : https://prove2.me/submissions/16090f8b-684e-43a0-8244-0344e24094cc

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Theorems.hex_34.hex_09.Thm_GlobalTheory_SBRestrProd_eventually_good
import Theorems.hex_93.hex_d1.Thm_GlobalTheory_SBRestrProd_locInd_eq_stdInd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SBRestrProd
theorem _root_.solution (d : 𝓞 F) (hd : d ≠ 0) (a z : κ → Af F) :
    (Function.mulSupport fun v : Pl F => locInd d a v fun i => evalV F v (z i)).Finite := by
    have hev : ∀ᶠ v : Pl F in cofinite, (algebraMap F (Fv F v) ((d : F)⁻¹) ∈ v.adicCompletionIntegers F ∧
        ∀ i, evalV F v (a i) ∈ v.adicCompletionIntegers F) ∧ ∀ i, evalV F v (z i) ∈ v.adicCompletionIntegers F :=
      (eventually_good d a).and (Filter.eventually_all.2 fun i => (z i).2)
    refine (Filter.eventually_cofinite.1 hev).subset fun v hv h => hv ?_
    show (locInd d a v fun i => evalV F v (z i)) = 1
    rw [locInd_eq_stdInd d hd a v h.1.1 h.1.2, stdInd, Set.indicator_of_mem (show (fun i => evalV F v (z i)) ∈ {x : κ → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} from fun i => h.2 i), Pi.one_apply]
end GlobalTheory.SBRestrProd
