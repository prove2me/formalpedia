-- Prove2me | solution 1 for GlobalTheory.GO.norm_map_of_finOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:46:36.82315+00:00
-- url     : https://prove2.me/submissions/042a2f6d-3671-4e8c-b082-4e3ebc743621

import Mathlib
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLocCharUnit
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_59.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormMapOfFinOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.GO
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) {ζ : Kˣ} (h : IsOfFinOrder ζ) : ‖σ (ζ : K)‖ = 1 := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 ?_
  rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, e, Units.val_one, map_one, norm_one]
end GlobalTheory.GO
