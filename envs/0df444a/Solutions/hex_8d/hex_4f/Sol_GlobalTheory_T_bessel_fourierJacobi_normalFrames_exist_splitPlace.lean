-- Prove2me | solution 1 for GlobalTheory.T.bessel_fourierJacobi_normalFrames_exist_splitPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:07:59.313766+00:00
-- url     : https://prove2.me/submissions/d0aebe9e-e163-46d8-8109-bc217b3f362c

import Mathlib
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiNormalFramesExistSplitPlace
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_f0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiNormalFramesExistSplitPlaceStatement
import Theorems.hex_ab.hex_09.Thm_GlobalTheory_LocMod_normalFrames_exist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocMod
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) (n : Type) [Fintype n] [DecidableEq n] (ρ : ℕ) (s : k), s ≠ 0 → (∀ (B : BesLev D ρ) (FA : GlobalTheory.LocMod.Frame k B.A.rank n), (∃ F, p.IsCoreFrame B s FA F) ∧ (∃ F : GlobalTheory.LocMod.Frame k B.V.rank (n ⊕ Fin (2 * ρ + 1)), p.IsBesFrame B s FA F) ∧ p.hz B ≠ 0) ∧ ∀ (J : JacLev D ρ) (hh : k), hh ≠ 0 → ∀ F₀ : GlobalTheory.LocMod.Frame k J.W₀.rank n, ∃ F : GlobalTheory.LocMod.Frame k J.W.rank (n ⊕ Fin (2 * ρ)), p.IsJacFrame J s hh F₀ F := by
  first | exact @GlobalTheory.LocMod.normalFrames_exist | exact GlobalTheory.LocMod.normalFrames_exist | (intros; apply GlobalTheory.LocMod.normalFrames_exist <;> assumption)
end _root_.GlobalTheory.T
