-- Prove2me | solution 1 for GlobalTheory.CharRankZ.exists_int_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:36.240695+00:00
-- url     : https://prove2.me/submissions/cbe73772-11cf-48c2-8038-4dcbd0b9813a

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_68.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.CharRankZ
namespace GlobalTheory.CharRankZ
theorem _root_.solution {E : Type} [Field E] [NumberField E] (a : 𝓞 E) (ha : a ≠ 0) :
    ∃ (c : ℤ) (b : 𝓞 E), c ≠ 0 ∧ (c : 𝓞 E) = a * b := by
  have hmem := Ideal.absNorm_mem (Ideal.span {a})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨(Ideal.absNorm (Ideal.span {a}) : ℤ), b, ?_, ?_⟩
  · exact_mod_cast fun h => ha (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h))
  · rw [Int.cast_natCast, ← hb, mul_comm]
end GlobalTheory.CharRankZ
