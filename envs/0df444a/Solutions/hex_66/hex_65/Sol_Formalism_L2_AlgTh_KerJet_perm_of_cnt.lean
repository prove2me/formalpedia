-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerJet.perm_of_cnt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:10:00.328158+00:00
-- url     : https://prove2.me/submissions/9214da70-8e16-44cf-8650-54696347e721

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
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
theorem solution {k : ℕ} (f g : Fin k → n) (h : cntVec f = cntVec g) :
    ∃ σ : Equiv.Perm (Fin k), g ∘ σ = f := by
  have hc : ∀ i, Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    intro i
    have := DFunLike.congr_fun h i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Formalism.L2.Th1.H.cntVec] using this
  refine ⟨Equiv.ofFiberEquiv (fun i => Fintype.equivOfCardEq (hc i)), ?_⟩
  funext a
  exact Equiv.ofFiberEquiv_map _ a
