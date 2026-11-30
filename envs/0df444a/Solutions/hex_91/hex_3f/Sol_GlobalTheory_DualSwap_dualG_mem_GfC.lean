-- Prove2me | solution 1 for GlobalTheory.DualSwap.dualG_mem_GfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:28:51.061182+00:00
-- url     : https://prove2.me/submissions/0eb0663a-f2fb-4cb1-8449-b431d94308aa

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
namespace GlobalTheory.DualSwap
theorem _root_.solution {g : GA D (dualSp S Λ hΛ)} (hg : g ∈ GfC (dualSp S Λ hΛ)) : dualG S Λ hΛ g ∈ GfC S := by
  have h : infHom S (dualG S Λ hΛ g) = invT (infHom (dualSp S Λ hΛ) g) := Units.ext rfl
  rw [GfC, MonoidHom.mem_ker] at hg ⊢
  rw [h, hg, map_one]
end GlobalTheory.DualSwap
