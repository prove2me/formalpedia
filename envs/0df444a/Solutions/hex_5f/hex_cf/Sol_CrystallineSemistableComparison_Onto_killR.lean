-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.killR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:02:21.888309+00:00
-- url     : https://prove2.me/submissions/cdf9dcf5-be06-4664-ac01-4ea3270f7e05

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_98.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLA
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (hK : HodgeKill) (K : Type) [Field K] [CharZero K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K))
    [IsProper q] [Smooth q] (i : W ⟶ Z) (π : Y ⟶ Z) [IsProper π] (p : Y ⟶ Spec (CommRingCat.of K)) (hp : π ≫ q = p)
    (pw : W ⟶ Spec (CommRingCat.of K)) (hw : i ≫ q = pw) (D : E.LineData Y) (d : ℕ) (hd : 0 < d)
    (hB : Nonempty (Blow q i π D d)) (e : Hdg p 1 2) (he : IsDlogFirstChernClass p D e) (a n a' n' : ℕ) (c : Hdg q a n) (y : Hdg q a' n')
    (hc : pullH π hp a n c = 0 ∨ ∃ (a₀ n₀ : ℕ) (ha : 1 + a₀ = a) (hn : 2 + n₀ = n) (w : Hdg p a₀ n₀),
      pullH π hp a n c = cupH p ha hn e w) (hy : pullH i hw a' n' y = 0) : cupH q rfl rfl c y = 0 := by
  subst hp hw
  exact hK K W Z Y q i π D d hd hB e he a n a' n' c y hc hy
