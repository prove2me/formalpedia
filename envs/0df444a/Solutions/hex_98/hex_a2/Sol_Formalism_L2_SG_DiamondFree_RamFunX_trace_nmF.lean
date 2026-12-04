-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.RamFunX.trace_nmF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:12:38.42401+00:00
-- url     : https://prove2.me/submissions/d46d3c21-8f32-4762-bf7e-6b4ac70ff9ed

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_c2.hex_8d.Thm_Formalism_L2_Col_RamFun_trace_trl
import Theorems.hex_48.hex_02.Thm_Formalism_L2_Col_RamFun_trl_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
variable [CharZero K]
variable [FiniteDimensional K M]
namespace Formalism.L2.SG.DiamondFree.RamFunX
theorem _root_.solution (i : ι) :
    LinearMap.trace K _ (nmF K M (G := G) i) = (finrank K ((∀ i, G i) → M) : K) := by
  unfold nmF
  rw [map_sum, Finset.sum_eq_single (1 : G i)]
  · rw [Pi.mulSingle_one, trl_one, LinearMap.trace_one]
  · intro g _ hg
    apply trace_trl
    intro h
    exact hg ((Pi.mulSingle_eq_one_iff).1 h)
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.DiamondFree.RamFunX
