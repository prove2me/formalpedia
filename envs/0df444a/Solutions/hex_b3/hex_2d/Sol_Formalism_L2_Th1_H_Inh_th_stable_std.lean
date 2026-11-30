-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.th_stable_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:24.515448+00:00
-- url     : https://prove2.me/submissions/87288fff-5d6a-43d0-988e-c2b8091b8f64

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_d2.hex_d1.Thm_Formalism_L2_Th1_H_Inh_th_stable
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution {m : Type} {x : m → ℂ} (hx : x ∈ stdLat L7 m) : cmTheta 1 7 • x ∈ stdLat L7 m := by
  rw [mem_stdLat] at hx ⊢
  exact fun i => th_stable (hx i)
end Formalism.L2.Th1.H.Inh
