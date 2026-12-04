-- Prove2me | solution 1 for Formalism.L2.Ker.chain_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:34.511413+00:00
-- url     : https://prove2.me/submissions/8cd3b07f-5f24-4859-87ec-0ffe2e0411fa

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_8c.hex_d9.Thm_Formalism_L2_Ker_natW_cast
import Theorems.hex_89.hex_20.Thm_Formalism_L2_Ker_nuLast_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution : StepDegIs := by
  intro X Pr R W u i hi τ
  unfold stepDeg opDeg
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [natW_cast, nuLast_eq W u i hi τ]
  have hN : 0 < R.N i := R.N_pos i
  have d0 : (W.lamTrue u i τ).detShift = (W.lamTrue u i τ).w ⟨R.N i - 1, by omega⟩ := by
    unfold DomWeight.detShift
    exact dif_pos hN
  have d1 : (W.nuW u (i + 1) τ).detShift = (W.nuW u (i + 1) τ).w ⟨R.N i - 1, by show R.N i - 1 < R.N i; omega⟩ := by
    unfold DomWeight.detShift
    exact dif_pos hN
  rw [d0, d1]
  show (W.lamN u i τ).w r + _ - ((W.lamN u i τ).w _ + _) + ((W.lamN u i τ).w _ + _) = (W.lamN u i τ).w r + _
  ring
end Formalism.L2.Ker
