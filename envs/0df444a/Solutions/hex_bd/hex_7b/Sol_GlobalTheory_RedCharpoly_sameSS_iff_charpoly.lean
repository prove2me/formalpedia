-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameSS_iff_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:56.218082+00:00
-- url     : https://prove2.me/submissions/eb9baaca-e449-44a1-8f04-91ebf601f181

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_d2.hex_3b.Thm_GlobalTheory_RedCharpoly_brauerNesbitt
import Theorems.hex_bc.hex_3b.Thm_GlobalTheory_RedCharpoly_charpoly_eq_cpOn
import Theorems.hex_48.hex_67.Thm_GlobalTheory_ConsCompare_cpOn_eq_of_sameFactors
import Theorems.hex_d4.hex_bd.Thm_GlobalTheory_ConsCompare_sameSS_of_charpoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {k G : Type} [Field k] [Group G]
namespace GlobalTheory.RedCharpoly
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : Representation k G V) (σ : Representation k G W) :
    SameSS ρ σ ↔ ∀ g, LinearMap.charpoly (ρ g) = LinearMap.charpoly (σ g) := by
  refine ⟨fun h g => ?_, fun h => GlobalTheory.ConsCompare.sameSS_of_charpoly_eq brauerNesbitt ρ σ h⟩
  haveI : FiniteDimensional k ρ.asModule := inferInstanceAs (FiniteDimensional k V)
  haveI : FiniteDimensional k σ.asModule := inferInstanceAs (FiniteDimensional k W)
  rw [charpoly_eq_cpOn, charpoly_eq_cpOn]
  exact GlobalTheory.ConsCompare.cpOn_eq_of_sameFactors _ h
end GlobalTheory.RedCharpoly
