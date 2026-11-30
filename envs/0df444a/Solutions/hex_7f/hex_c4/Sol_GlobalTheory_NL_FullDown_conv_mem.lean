-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.conv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:57:57.51839+00:00
-- url     : https://prove2.me/submissions/402b46ce-87be-4c65-af45-230d84cdee67

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_54.hex_96.Thm_GlobalTheory_NL_FullDown_conv_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullDown
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.FullDown
theorem _root_.solution (e : PowerSeries L) {u : ℤ → M} (hu : Bd u) (D : Submodule L M) (hD : ∀ k, u k ∈ D)
    (k : ℤ) : conv e u k ∈ D := by
  unfold conv
  rw [finsum_eq_sum _ (conv_finite e hu k)]
  exact D.sum_mem fun j _ => D.smul_mem _ (hD _)
end GlobalTheory.NL.FullDown
