-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.form_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:13:05.497141+00:00
-- url     : https://prove2.me/submissions/21b2ac17-8976-4b96-b8e4-802128169e8d

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
open KaehlerDifferential
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {d a : ℕ}
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (g₀ : A) (g : Fin a → A) (p : Fin a → Fin d → A)
    (hp : ∀ k, KaehlerDifferential.D K A (g k) = ∑ i, p k i • b i) :
    form K g₀ g = ∑ I : Fin a → Fin d, (g₀ * ∏ k, p k (I k)) • exteriorPower.ιMulti A a (b ∘ I) := by
  unfold form
  have e : (fun k => KaehlerDifferential.D K A (g k)) = fun k => ∑ i, p k i • b i := funext hp
  rw [e]
  have := (exteriorPower.ιMulti A a (M := Ω[A⁄K])).toMultilinearMap.map_sum (fun k i => p k i • b i)
  change (exteriorPower.ιMulti A a (M := Ω[A⁄K])) _ = _ at this
  rw [this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h2 := (exteriorPower.ιMulti A a (M := Ω[A⁄K])).toMultilinearMap.map_smul_univ (fun k => p k (I k)) (fun k => b (I k))
  rw [mul_smul]
  exact congrArg (g₀ • ·) h2
end GlobalTheory.CompanionTheory.AffOmP
