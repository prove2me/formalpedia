-- Prove2me | solution 1 for GlobalTheory.JointHarm.MultiOp.prod_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:00.13078+00:00
-- url     : https://prove2.me/submissions/07eb0b07-f1fd-423a-8920-482c7e623e33

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOperatorLowestWeightHolomorphicKTypeStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectorsStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFamilyLowLieAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MultiOp
variable {ι : Type} [Fintype ι] {R : Type} [Ring R] [Algebra ℂ R] {L : ι → Type} [∀ i, AddCommGroup (L i)]
  [∀ i, Module ℂ (L i)]
namespace GlobalTheory.JointHarm.MultiOp
theorem _root_.solution (U : ∀ i, L i →ₗ[ℂ] R) (hU : ∀ i j, i ≠ j → ∀ a b, Commute (U i a) (U j b))
    (v : ∀ i, L i) (i : ι) (u : L i) :
    Finset.univ.noncommProd (fun j => U j (Function.update v i u j)) (pw U hU _ _) =
      (Finset.univ.erase i).noncommProd (fun j => U j (v j)) (pw U hU _ _) * U i u := by
  rw [← Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ i)]
  congr 1
  · apply Finset.noncommProd_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Function.update_self]
end GlobalTheory.JointHarm.MultiOp
