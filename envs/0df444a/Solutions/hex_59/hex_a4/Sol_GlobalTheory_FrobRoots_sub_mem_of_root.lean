-- Prove2me | solution 1 for GlobalTheory.FrobRoots.sub_mem_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:37.993931+00:00
-- url     : https://prove2.me/submissions/c0a1eed4-7241-4702-9cfb-d526f430a3de

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
import Theorems.hex_f1.hex_ab.Thm_GlobalTheory_FrobRoots_coeff_pow_eq
import Theorems.hex_b6.hex_f0.Thm_GlobalTheory_FrobRoots_sub_mem_of_three

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal
namespace GlobalTheory.FrobRoots
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P u a v : OC l} (hlP : ((l : ℕ) : OC l) ∈ span {P})
    {x y : OCb l} {m : ℕ} (hxy : y ^ (l ^ m) = x)
    (ha : PreTilt.coeff m x = Ideal.Quotient.mk (span {((l : ℕ) : OC l)}) a) (hav : a - v ∈ span {P})
    (hu : P ∣ u - y.untilt) : u - v ∈ span {P} := by
  refine sub_mem_of_three _ (Ideal.mem_span_singleton.2 hu) ?_ hav
  refine span_le.2 (Set.singleton_subset_iff.2 hlP) ?_
  rw [← hxy, coeff_pow_eq, ← PreTilt.mk_untilt_eq_coeff_zero] at ha
  exact Ideal.Quotient.eq.1 ha
end GlobalTheory.FrobRoots
