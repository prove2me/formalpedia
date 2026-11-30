-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:14:49.851128+00:00
-- url     : https://prove2.me/submissions/484273f0-081a-4d3c-9012-4c4886891ca7

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} {N : ℕ}
    {Y : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E} (hY : IsRoots l L mk N Y) (q : Fin n → LevQ Dw l) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ s ∈ l.Mb, ∃ U : Matrix (Fin n) (Fin r) E, (∀ b, U b ∈ L) ∧
      ((s : E) ^ j) • Y q = ((2 * N : ℕ) : E) • U := by
  have hb : ∀ b, ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • Y q b = (2 * N) • u := fun b => (hY q b).2
  choose j hj using hb
  refine ⟨Finset.univ.sup j, fun i hi s hs => ?_⟩
  have hu : ∀ b, ∃ u ∈ L, (s ^ i) • Y q b = (2 * N) • u := fun b =>
    hj b _ (Ideal.pow_le_pow_right (le_trans (Finset.le_sup (Finset.mem_univ b)) hi)
      (Ideal.pow_mem_pow hs i))
  choose U hUL hU using hu
  refine ⟨fun b => U b, hUL, ?_⟩
  funext b
  show ((s : E) ^ i) • Y q b = ((2 * N : ℕ) : E) • U b
  rw [Nat.cast_smul_eq_nsmul, ← hU b, ← algebraMap_smul E (s ^ i) (Y q b), map_pow]
end GlobalTheory.Dict.RootsMove
