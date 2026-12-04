-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.sum_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:40:27.708488+00:00
-- url     : https://prove2.me/submissions/0d62d6db-50b6-4577-8649-085396bfe577

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
variable {O : Type} [CommRing O]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution {LL W ι : Type} [Field LL] [AddCommGroup W] [Module LL W] [Fintype ι]
    (p : ι → Submodule LL W) (hp : iSupIndep p) (U : Submodule LL W) [Module.Finite LL ↥U]
    (hU : ∀ i, p i ≤ U) : ∑ i, finrank LL ↥(p i) ≤ finrank LL ↥U := by
  classical
  haveI : ∀ i, Module.Finite LL ↥(p i) := fun i => Submodule.finiteDimensional_of_le (hU i)
  have hinj := hp.dfinsupp_lsum_injective
  rw [← Module.finrank_directSum]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((DFinsupp.lsum ℕ (M := fun i => ↥(p i)) fun i => (p i).subtype)).codRestrict U ?_) ?_
  · intro x
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    exact Submodule.sum_mem _ fun i _ => hU i (x i).2
  · intro x y h
    exact hinj (congrArg Subtype.val h)
end GlobalTheory.H1fGeneratorBoundAlt
