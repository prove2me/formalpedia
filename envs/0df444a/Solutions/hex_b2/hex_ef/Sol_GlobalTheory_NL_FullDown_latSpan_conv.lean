-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.latSpan_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:23.161398+00:00
-- url     : https://prove2.me/submissions/3572c882-f649-458b-b979-cbf1cd0c7d91

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_a2.hex_d6.Thm_GlobalTheory_NL_FullDown_conv_mul
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_NL_FullDown_conv_latSpan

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
theorem _root_.solution {ι : Type} (ex : ι → ℤ → M) (hs : ∀ x, Bd (ex x)) (q : PowerSeries L) (f : ℤ → M)
    (hf : f ∈ latSpan (LL := L) ex) : Bd f ∧ conv q f ∈ latSpan (LL := L) ex :=
  conv_latSpan ex hs q (latSpan (LL := L) ex)
    (fun e x => Submodule.subset_span ⟨e * q, x, (conv_mul _ _ (hs x)).symm⟩) f hf
end GlobalTheory.NL.FullDown
