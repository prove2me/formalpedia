-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.conv_latSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:15.653402+00:00
-- url     : https://prove2.me/submissions/34fe177a-c6e2-4d6c-8e3d-9cc5feb14791

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_a2.hex_d6.Thm_GlobalTheory_NL_FullDown_conv_mul
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_NL_FullDown_conv_add
import Theorems.hex_d2.hex_59.Thm_GlobalTheory_NL_FullDown_conv_smul
import Theorems.hex_63.hex_a4.Thm_GlobalTheory_NL_FullDown_conv_zero
import Theorems.hex_7f.hex_a5.Thm_GlobalTheory_NL_FullDown_Bd_add
import Theorems.hex_ad.hex_ba.Thm_GlobalTheory_NL_FullDown_Bd_smul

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
theorem _root_.solution {ι : Type} (ex : ι → ℤ → M) (hs : ∀ x, Bd (ex x)) (q : PowerSeries L)
    (Λ : Submodule L (ℤ → M)) (hx : ∀ (e : PowerSeries L) x, conv e (conv q (ex x)) ∈ Λ) (f : ℤ → M)
    (hf : f ∈ latSpan (LL := L) ex) : Bd f ∧ conv q f ∈ Λ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, x, rfl⟩ := hf
    refine ⟨(hs x).conv e, ?_⟩
    rw [← conv_mul _ _ (hs x), mul_comm, conv_mul _ _ (hs x)]
    exact hx e x
  | zero => exact ⟨⟨0, fun _ _ => rfl⟩, by rw [conv_zero]; exact Λ.zero_mem⟩
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, by rw [conv_add _ hf.1 hg.1]; exact Λ.add_mem hf.2 hg.2⟩
  | smul c f _ hf => exact ⟨hf.1.smul c, by rw [conv_smul _ _ hf.1]; exact Λ.smul_mem c hf.2⟩
end GlobalTheory.NL.FullDown
