-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.map_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:09.123557+00:00
-- url     : https://prove2.me/submissions/a921e92d-df60-487a-bf51-108c43095baa

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_b2.hex_ef.Thm_GlobalTheory_NL_FullDown_latSpan_conv
import Theorems.hex_76.hex_e4.Thm_GlobalTheory_NL_FullDown_Tw_conv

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
theorem _root_.solution {ι : Type} (ex : ι → ℤ → M) (hs : ∀ x, Bd (ex x)) {p : L} (hp : p ≠ 0)
    (φ : M →ₗ[L] M) (e : PowerSeries L) (f : ℤ → M)
    (hf : f ∈ (latSpan (LL := L) ex).map (Tw p φ)) : conv e f ∈ (latSpan (LL := L) ex).map (Tw p φ) := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨h1, h2⟩ := latSpan_conv ex hs (PowerSeries.rescale p⁻¹ e) g hg
  refine ⟨_, h2, ?_⟩
  rw [Tw_conv hp φ _ h1, PowerSeries.rescale_rescale, inv_mul_cancel₀ hp, PowerSeries.rescale_one]
  rfl
end GlobalTheory.NL.FullDown
