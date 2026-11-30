-- Prove2me | solution 1 for GlobalTheory.LevDesc.nonempty_addEquiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:17:34.981888+00:00
-- url     : https://prove2.me/submissions/015648da-86c5-471f-9f61-a0fa6351c0cf

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_df.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActLevIffLevelActionOver
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevel
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCoprimeOfNatCast
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open GlobalTheory GlobalTheory.LevDesc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : Datum H) (l : Level H)
variable {Dw l}
namespace GlobalTheory.LevDesc
theorem _root_.solution {M : Type} [AddCommGroup M] {p r : ℕ} [hp : Fact p.Prime] (h : ∀ x : M, p • x = 0)
    (hN : Nat.card M = p ^ r) : Nonempty (M ≃+ (Fin r → ZMod p)) := by
  haveI : Finite M := Nat.finite_of_card_ne_zero (hN ▸ pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨inst⟩ : Nonempty (Module (ZMod p) M) := ⟨AddCommGroup.zmodModule h⟩
  have hf : Module.finrank (ZMod p) M = Module.finrank (ZMod p) (Fin r → ZMod p) := by
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := M)
    rw [hN, Nat.card_zmod] at this
    rw [Module.finrank_fin_fun]
    exact (Nat.pow_right_injective hp.out.two_le this).symm
  haveI : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod p) M (Fin r → ZMod p) hf).toAddEquiv⟩
end GlobalTheory.LevDesc
