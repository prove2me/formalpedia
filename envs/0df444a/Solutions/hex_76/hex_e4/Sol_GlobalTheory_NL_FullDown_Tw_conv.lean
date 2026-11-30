-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.Tw_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:02:59.640488+00:00
-- url     : https://prove2.me/submissions/1c02d1fb-884e-490d-8153-c76e25f29815

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_54.hex_96.Thm_GlobalTheory_NL_FullDown_conv_finite
import Theorems.hex_f0.hex_f2.Thm_GlobalTheory_NL_FullDown_Tw_apply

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
theorem _root_.solution {p : L} (hp : p ≠ 0) (φ : M →ₗ[L] M) (e : PowerSeries L) {f : ℤ → M} (hf : Bd f) :
    Tw p φ (conv e f) = conv (PowerSeries.rescale p e) (Tw p φ f) := by
  funext k
  rw [Tw_apply]
  unfold conv
  have h := map_finsum ((p ^ k) • φ) (conv_finite e hf k)
  rw [LinearMap.smul_apply] at h
  rw [h]
  refine finsum_congr fun j => ?_
  rw [LinearMap.smul_apply, map_smul, Tw_apply, PowerSeries.coeff_rescale, smul_smul, smul_smul]
  congr 1
  rw [zpow_sub₀ hp, zpow_natCast]
  field_simp
end GlobalTheory.NL.FullDown
