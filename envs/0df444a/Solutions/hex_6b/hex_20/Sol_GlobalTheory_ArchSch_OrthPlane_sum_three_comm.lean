-- Prove2me | solution 1 for GlobalTheory.ArchSch.OrthPlane.sum_three_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:40:14.404757+00:00
-- url     : https://prove2.me/submissions/3c317eff-4a2c-4713-8b52-85550691141f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch GlobalTheory.ArchSch.OrthPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ArchSch.OrthPlane
theorem _root_.solution {A α β γ : Type} [AddCommMonoid A] [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → A) :
    ∑ j, ∑ l, ∑ m, f j l m = ∑ m, ∑ j, ∑ l, f j l m := by
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [Finset.sum_comm]
end GlobalTheory.ArchSch.OrthPlane
