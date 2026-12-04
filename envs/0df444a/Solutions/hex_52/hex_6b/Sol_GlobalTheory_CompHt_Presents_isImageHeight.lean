-- Prove2me | solution 1 for GlobalTheory.CompHt.Presents.isImageHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:26:02.617886+00:00
-- url     : https://prove2.me/submissions/68895159-5681-4861-9e40-3cdb8d1bbcfe

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_ChowHt_IsChowForm_isChowFormInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
variable [NumberField K] [Module (𝓞 K) V]
variable {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V} {ev : V →ₗ[K] Ω} {D : ℕ}
namespace GlobalTheory.CompHt
namespace Presents
theorem _root_.solution {T : Adelic.HermSys K} (hT : Presents T Nm L ev) {h : ℝ} (hh : T.IsHeight h) :
    IsImageHeight Nm L ev T.D h := by
  obtain ⟨b, hF, hI⟩ := hT
  obtain ⟨δ, f, -, hf, e⟩ := hh
  exact ⟨_, _, b, T.w, T.A, δ, f, hF, hI ▸ hf.isChowFormInt, e⟩
end Presents
end GlobalTheory.CompHt
