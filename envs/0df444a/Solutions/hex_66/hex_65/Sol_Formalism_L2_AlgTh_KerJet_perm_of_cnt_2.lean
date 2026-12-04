-- Prove2me | solution 2 for Formalism.L2.AlgTh.KerJet.perm_of_cnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:53.409771+00:00
-- url     : https://prove2.me/submissions/9e8481b1-3c0e-4e2c-8f88-4f5e7fc7800c

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Theorems.hex_6f.hex_e4.Thm_Formalism_L2_AlgTh_KerJet_card_fib
import Theorems.hex_c1.hex_30.Thm_Formalism_L2_Th1_H_cntVec_apply
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (taylorMv cntVec cntVec_apply taylorMv_coeff)
open Formalism.L2.Ker (DVar VCx coordX derivAt0)
open Formalism.DworkPowerSeriesWeights (mfact)
open Formalism.L2.AlgTh.KerJet
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.KerJet
theorem _root_.solution {k : ℕ} (f g : Fin k → n) (h : cntVec f = cntVec g) :
    ∃ σ : Equiv.Perm (Fin k), g ∘ σ = f := by
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) (fun i => Fintype.equivOfCardEq (by rw [card_fib, card_fib, h])), ?_⟩
  funext a
  exact Equiv.ofFiberEquiv_map _ a
end Formalism.L2.AlgTh.KerJet
