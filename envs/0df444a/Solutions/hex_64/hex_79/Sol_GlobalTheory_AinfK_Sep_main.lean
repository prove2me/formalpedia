-- Prove2me | solution 1 for GlobalTheory.AinfK.Sep.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:40.22015+00:00
-- url     : https://prove2.me/submissions/8b027290-72a8-4748-ba9d-b0168514e383

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZero
import Theorems.hex_e2.hex_d5.Thm_GlobalTheory_AinfK_Sep_chain_eq_zero
import Theorems.hex_44.hex_f5.Thm_GlobalTheory_AinfK_Sep_red_eq_zero
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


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
open GlobalTheory GlobalTheory.AinfK GlobalTheory.AinfK.Sep
namespace GlobalTheory.AinfK.Sep
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (w : ℕ → AK K), (∀ n, frobq K (w (n + 1)) = w n) →
    (∀ n, thetaK K (w n) = 0) → w 0 = 0 := fun _ _ K w h1 h2 =>
  (exists_unif (K := K)).elim fun π hπ =>
    haveI := complete_pi hπ
    chain_eq_zero (frobq K).toRingHom (thetaK K) (inO K π) (frobq_inO K π) (eq_zero_of_mul_pi hπ)
      (fun _ h => (mul_eq_zero.1 h).resolve_left fun h0 =>
        (map_ne_zero_iff _ (intToOC_injective K)).2 hπ.ne_zero ((thetaK_inO π).symm.trans h0))
      (fun v a b => Ideal.mem_span_singleton.1 ((ker_red hπ).le (red_eq_zero K hπ v a b))) w h1 h2
end GlobalTheory.AinfK.Sep
