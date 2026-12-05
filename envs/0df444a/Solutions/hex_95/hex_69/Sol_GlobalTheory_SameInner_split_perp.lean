-- Prove2me | solution 1 for GlobalTheory.SameInner.split_perp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:13.046924+00:00
-- url     : https://prove2.me/submissions/82694466-7d4a-4018-8fbd-4efdfee76f87

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_51.hex_2d.Thm_GlobalTheory_SameInner_isoX
import Theorems.hex_b1.hex_c4.Thm_GlobalTheory_SameInner_latSpan_le
import Theorems.hex_12.hex_42.Thm_GlobalTheory_SameInner_spanF_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T : E} (F0 : FlagG S r T)
open Formalism.L2.SG.Saturated
theorem solution {f : Fin r → S.V} (hd : DualFr F0.e f) {aa aa' : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E}
    {L Λ : Submodule (𝓞 E) S.V} (hL : ∀ x ∈ L, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (f a) x = 0)
    (hΛ : Λ = latSpan aa F0.e ⊔ L ⊔ latSpan aa' f) {m : S.V} (hm : m ∈ Λ) (hp : ∀ a, S.hT (F0.e a) m = 0) :
    ∃ s ∈ Submodule.span E (Set.range F0.e), ∃ l ∈ L, m = s + l := by
  rw [hΛ] at hm
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.1 hm
  obtain ⟨s, hs, l, hl, rfl⟩ := Submodule.mem_sup.1 hy
  have hs' := latSpan_le aa F0.e hs
  have ht' := latSpan_le aa' f ht
  have ht0 : t = 0 := by
    refine spanF_zero hd ht' fun a => ?_
    have := hp a
    simp only [map_add, isoX hd (Submodule.subset_span ⟨a, rfl⟩) hs', (hL l hl a).1, zero_add] at this
    exact this
  exact ⟨s, hs', l, hl, by simp [ht0]⟩
