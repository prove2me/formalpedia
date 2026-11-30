-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.besselOf.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:36.455985+00:00
-- url     : https://prove2.me/submissions/db6f0094-2120-4b77-a2e5-f1f07b6869de

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_86.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAnnihilatorIntegerLatticeStatement
import Definitions.hex_e9.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScaledNontrivialCharacterStatement
import Definitions.hex_d6.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BesselEstimates_ValLtOneOfNabs
import Theorems.hex_f0.hex_5c.Thm_GlobalTheory_T_exists_scaled_nontrivial_character


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
theorem _root_.solution {ψ : AddChar k Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (m : ℕ) {a : k}
    (ha : valuation k a < 1) :
    ∃ d : k, ψ d ≠ 1 ∧ ∀ c : k, c ∈ 𝒪[k] → Pi.single (Fin.last m) (c * d) ∈ Mz ψ m a := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, ψ c ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hψ1 (DFunLike.ext _ _ (fun c => by rw [hcon c, AddChar.one_apply]))
  obtain ⟨d, hd, -, hd2⟩ := GlobalTheory.T.exists_scaled_nontrivial_character k ψ hψ a c₀ ha hc₀
  refine ⟨d, hd, fun c hc t ht => ?_⟩
  rw [dotProduct_single]
  have := hd2 (t (Fin.last m) * c) (mul_mem (ht _) hc)
  rw [← this]
  congr 1
  ring
end PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
