-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.v_card_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:12.4578+00:00
-- url     : https://prove2.me/submissions/7836a408-18a1-437f-93ff-c5bd3d45b5c4

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F]
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hv : v.Integers R) (hpv : v (p : C) < 1)
    [CharP F p] : v ((Fintype.card F : C) - 1) = 1 := by
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hlt : v ((Fintype.card F : C)) < 1 := by
    rw [hn, Nat.cast_pow, map_pow]
    exact pow_lt_one₀ (by simp) hpv n.pos.ne'
  have h1 : v (-1 : C) = 1 := by rw [Valuation.map_neg, map_one]
  have hadd := v.map_add_eq_of_lt_right (x := (Fintype.card F : C)) (y := -1) (by rwa [h1])
  rw [sub_eq_add_neg, hadd, h1]
end PositivityTheory.HtPt.Ri
