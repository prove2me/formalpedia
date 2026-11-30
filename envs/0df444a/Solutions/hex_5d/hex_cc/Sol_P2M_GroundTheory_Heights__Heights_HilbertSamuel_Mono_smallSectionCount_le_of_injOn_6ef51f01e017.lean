-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:24.721943+00:00
-- url     : https://prove2.me/submissions/0e83e9e8-db0d-4e0b-82f4-be52cf5a6931

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution {P Q : ℕ → Ω → Prop} {La La' : ℕ → AddSubgroup Ω} {n : ℕ} (φ : Ω → Ω)
    (hinj : Set.InjOn φ (La n)) (hmaps : ∀ s ∈ La n, P n s → φ s ∈ La' n ∧ Q n (φ s))
    (hfin : {s : La' n | Q n (s : Ω)}.Finite) : smallSectionCount P La n ≤ smallSectionCount Q La' n := by
  unfold smallSectionCount
  have : Finite {s : La' n // Q n (s : Ω)} := hfin.to_subtype
  have hle : Nat.card {s : La n // P n (s : Ω)} ≤ Nat.card {s : La' n // Q n (s : Ω)} :=
    Nat.card_le_card_of_injective
      (fun s => ⟨⟨φ s.1, (hmaps s.1 s.1.2 s.2).1⟩, (hmaps s.1 s.1.2 s.2).2⟩)
      (fun s t hst => by
        have h1 : φ s.1 = φ t.1 := congrArg (fun u : {s : La' n // Q n (s : Ω)} => ((u.1 : La' n) : Ω)) hst
        exact Subtype.ext (Subtype.ext (hinj s.1.2 t.1.2 h1)))
  rcases Nat.eq_zero_or_pos (Nat.card {s : La n // P n (s : Ω)}) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
