-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.rep_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:08.737555+00:00
-- url     : https://prove2.me/submissions/5acc8acc-ba38-4595-9e3f-3114f384cdca

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution {Pt : VC D N N' → Prop} {G : VC D N N' → ℂ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (s : ι → VC D N N') (hc : ∀ i, Good lam (c i)) (hs : ∀ i, Pt (s i)) :
    Rep lam T Pt (fun z => ∑ i, c i * U D T (s i) G z) G := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => c (e.symm k), fun k => s (e.symm k), fun k => hc _, fun k => hs _, ?_⟩
  funext z
  exact (Fintype.sum_equiv e.symm _ _ (fun k => rfl)).symm
end Formalism.L2.KerInert.ISd
