-- Prove2me | solution 1 for GlobalTheory.RegSW.Model.hypotheses_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:36.350308+00:00
-- url     : https://prove2.me/submissions/43552829-a327-4677-b31b-19470c74db4b

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_RegSW_Model_isAniso_zero
import Theorems.hex_eb.hex_a4.Thm_GlobalTheory_RegSW_Model_not_isAniso
import Theorems.hex_16.hex_32.Thm_GlobalTheory_RegSW_Model_exists_isMaj
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_RegSW_Model_exists_haar_Kmax
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.Model
namespace GlobalTheory.RegSW.Model
theorem _root_.solution (D : D7) : ∃ (ψ : AddChar (AF D.host.F) ℂ) (V T T' T₀ : HSp D) (t r' : ℕ)
    (_ : HypDec T T' t) (_ : HypDec T' T₀ r'), IsStdChar D ψ (-1) ∧
    T.rank + T'.rank = 2 * V.rank ∧ T'.rank < T.rank ∧ 0 < T'.rank ∧ IsAniso T₀ ∧ 0 < r' ∧ ¬ IsAniso T' ∧
    (∃ a, IsMaj V a) ∧ (∃ b', IsMaj T' b') ∧ (∃ θ : InfFam D, IsInfFam θ) ∧
    (∃ μ₀ 𝓕₀, IsCovolOne (ratL T V) μ₀ 𝓕₀) ∧ (∃ μ₁ 𝓕₁, IsCovolOne (ratMx D t (dblSp V).rank) μ₁ 𝓕₁) ∧
    (∃ m : Measure (GA D T'), m.IsHaarMeasure) ∧
    ∃ b, IsMaj T b ∧ ∃ ν : Measure (Kmax T b), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
  obtain ⟨hθ, ψ, hψ⟩ := Ker.exists_infFam_and_stdChar D
  obtain ⟨b, hb⟩ := exists_isMaj (diagSp D 4 ![false, true, false, true] 2 2)
  exact ⟨ψ, diagSp D 3 ![false, false, false] 3 0, _, _, _, 1, 1, hypFour D, hypTwo D, hψ, rfl, (by decide : 2 < 4),
    (by decide : 0 < 2), isAniso_zero D, Nat.one_pos, not_isAniso (hypTwo D) Nat.one_pos, exists_isMaj _, exists_isMaj _, hθ,
    exists_isCovolOne D _ _, exists_isCovolOne D _ _, ⟨Measure.haar, inferInstance⟩, b, hb, exists_haar_Kmax _ b⟩
end GlobalTheory.RegSW.Model
