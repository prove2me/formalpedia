-- Prove2me | solution 1 for period_ring_base.BaseA.uB_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:55:04.838071+00:00
-- url     : https://prove2.me/submissions/a13b7f3a-2a6f-4980-896d-7fddb969c3d5

import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
import Definitions.hex_47.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_BaseFixed
import Theorems.hex_21.hex_d5.Thm_period_ring_base_BaseA_uB_root
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_df.hex_db.Thm_PositivityTheory_LocInh_uB_algebraMap
import Theorems.hex_49.hex_e4.Thm_period_ring_base_BaseA_qB_eq
import Theorems.hex_57.hex_fd.Thm_period_ring_base_EstT_qB_mem_ainf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseA
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseA
theorem _root_.solution (c : ↥(Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l)) : PositivityTheory.LocInh.uB l c ∈ Ainf' l := by
  obtain ⟨c, hc⟩ := c
  have e : (Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l).toSubalgebra =
      Algebra.adjoin ℚ_[l] {x : PadicAlgCl l | ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ x ^ m = 1} :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have adj : ∀ x, x ∈ Algebra.adjoin ℚ_[l] {x : PadicAlgCl l | ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ x ^ m = 1} →
      x ∈ Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l := fun x hx => by
    have : x ∈ (Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l).toSubalgebra := e ▸ hx
    exact this
  have key : ∀ x ∈ Algebra.adjoin ℚ_[l] {x : PadicAlgCl l | ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ x ^ m = 1},
      ∀ h : x ∈ Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l, PositivityTheory.LocInh.uB l ⟨x, h⟩ ∈ Ainf' l := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro h
      obtain ⟨m, hm, hl, hxm⟩ := hx
      exact uB_root hm (Nat.Coprime.symm (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hl)) hxm h
    | algebraMap r =>
      intro h
      have : (⟨algebraMap ℚ_[l] (PadicAlgCl l) r, h⟩ : ↥(Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l)) =
          algebraMap ℚ_[l] ↥(Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l) r := rfl
      rw [this, PositivityTheory.LocInh.uB_algebraMap, ← qB_eq]
      exact EstT.qB_mem_ainf r
    | add x y hx hy ihx ihy =>
      intro h
      have : (⟨x + y, h⟩ : ↥(Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l)) = ⟨x, adj x hx⟩ + ⟨y, adj y hy⟩ := rfl
      rw [this, map_add]
      exact Subring.add_mem _ (ihx (adj x hx)) (ihy (adj y hy))
    | mul x y hx hy ihx ihy =>
      intro h
      have : (⟨x * y, h⟩ : ↥(Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l)) = ⟨x, adj x hx⟩ * ⟨y, adj y hy⟩ := rfl
      rw [this, map_mul]
      exact Subring.mul_mem _ (ihx (adj x hx)) (ihy (adj y hy))
  exact key c (by have : c ∈ (Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l).toSubalgebra := hc; rwa [e] at this) hc
end period_ring_base.BaseA
