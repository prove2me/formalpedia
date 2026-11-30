-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.factorization_bound_mono_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:32:08.887131+00:00
-- url     : https://prove2.me/submissions/ad498639-7ba5-45f6-8ef6-12c35947e476

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Theorems.hex_4f.hex_c6.Thm_Formalism_MainNotions_flipOneThree_Pf_factorization_bound_mono_lattices
import Theorems.hex_c4.hex_04.Thm_Formalism_MainNotions_flipOneThree_Pf_scaled_submodule_mono_exponent
import Theorems.hex_01.hex_5c.Thm_Formalism_MainNotions_flipOneThree_Pf_uniformizer_image_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) {t t' : ℕ} (h : t ≤ t')
    (c : ℕ) (e : Edge R.W R.Qq (m + 1)) {n : ℕ} {D : ℝ} (hf : FacL R lam0 t c e n D) : FacL R lam0 t' c e n D := by
  unfold FacL at *
  refine factorization_bound_mono_lattices p _ ?_ ?_ hf
  · unfold CCL
    exact inf_le_inf (inf_le_inf (scaled_submodule_mono_exponent _ (uniformizer_image_ne_zero R) _ h) le_rfl) le_rfl
  · unfold CCL'
    exact inf_le_inf (inf_le_inf (scaled_submodule_mono_exponent _ (uniformizer_image_ne_zero R) _ h) le_rfl) le_rfl
end Formalism.MainNotions.flipOneThree.Pf
