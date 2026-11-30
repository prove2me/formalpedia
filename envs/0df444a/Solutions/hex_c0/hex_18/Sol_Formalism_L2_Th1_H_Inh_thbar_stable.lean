-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.thbar_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:34.480212+00:00
-- url     : https://prove2.me/submissions/97f05003-760f-40a3-bc75-137cf44406a4

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_d6.hex_a5.Thm_Formalism_L2_Th1_H_Inh_mem7
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_49.hex_0d.Thm_Formalism_L2_Th1_F_cmStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution {x : ℂ} (hx : x ∈ L7.lattice) : conj th * x ∈ L7.lattice := by
  rw [mem7] at hx ⊢
  have := Formalism.L2.Th1.F.cmStable 1 1 2 7 one_pos (by norm_num) (by norm_num) 1 (-1) x hx
  have h2 : conj th = 1 - th := by rw [← th_rel.2.1]; ring
  rw [h2]
  simpa [sub_eq_add_neg] using this
end Formalism.L2.Th1.H.Inh
