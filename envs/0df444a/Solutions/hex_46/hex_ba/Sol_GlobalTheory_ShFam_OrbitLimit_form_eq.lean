-- Prove2me | solution 1 for GlobalTheory.ShFam.OrbitLimit.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:44.396482+00:00
-- url     : https://prove2.me/submissions/cdc3d837-281f-41b4-8f47-2f10b9b08cd6

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
import Theorems.hex_fa.hex_51.Thm_GlobalTheory_ShFam_OrbitLimit_sum_castLE
import Theorems.hex_dc.hex_ff.Thm_Formalism_L2_Pj_sum_castLE
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit
namespace GlobalTheory.ShFam.OrbitLimit
theorem _root_.solution {N p : ℕ} (hp : p ≤ N) (u : Fin N → ℂ) :
    star u ⬝ᵥ Jm N p *ᵥ u = ((2 * nsq (fun j => u (Fin.castLE hp j)) - nsq u : ℝ) : ℂ) := by
  rw [nsq, nsq, sum_castLE hp (fun a => ‖u a‖ ^ 2), Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
    dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Jm, mulVec_diagonal, mul_left_comm, Pi.star_apply, Complex.star_def, Complex.conj_mul', sgn]
  split_ifs <;> push_cast <;> ring
end GlobalTheory.ShFam.OrbitLimit
