-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.intP_integ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:13.168549+00:00
-- url     : https://prove2.me/submissions/fa374146-9859-4ceb-a237-2d15fb395838

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_f7.hex_5b.Thm_PositivityTheory_KB_JoinReconstruction_pos_convex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
section Mean
variable {G : Type} [Group G]
end Mean
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem isClosed_sx (q : ℕ) : IsClosed (sx q) := by
  show IsClosed ({t : Fin q → ℝ | ∀ j, 0 ≤ t j} ∩ {t | ∑ j, t j ≤ 1})
  refine IsClosed.inter ?_ ?_
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · exact isClosed_le (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const
private theorem isCompact_sx (q : ℕ) : IsCompact (sx q) := by
  refine (isCompact_Icc (a := (0 : Fin q → ℝ)) (b := 1)).of_isClosed_subset (isClosed_sx q) ?_
  intro t ht
  have ht' : (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1 := ht
  exact ⟨fun j => ht'.1 j, fun j => (Finset.single_le_sum (fun i _ => ht'.1 i) (Finset.mem_univ j)).trans ht'.2⟩
private theorem pt_mem_Pos_of_mem_sx {q : ℕ} (y : Fin (q + 1) → Pos L N) {t : Fin q → ℝ} (ht : t ∈ sx q) :
    pt (fun j => (y j).1) t ∈ Pos L N := by
  have ht' : (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1 := ht
  have hw : ∀ i ∈ Finset.univ, 0 ≤ (Fin.cons (1 - ∑ j, t j) t : Fin (q + 1) → ℝ) i := by
    intro i _
    induction i using Fin.cases with
    | zero => simpa using ht'.2
    | succ j => simpa using ht'.1 j
  have h1 : ∑ i, (Fin.cons (1 - ∑ j, t j) t : Fin (q + 1) → ℝ) i = 1 := by
    simp [Fin.sum_univ_succ]
  have hmem := pos_convex.sum_mem hw h1 (fun i _ => (y i).2)
  convert hmem using 1
  simp only [pt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sub_smul, one_smul]
  abel
end PositivityTheory.KB.JoinReconstruction
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
set_option maxHeartbeats 1000000
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ContinuousOn ω (Pos L N)) (y : Fin (q + 1) → Pos L N) :
    IntegrableOn (fun t => ω (pt (fun j => (y j).1) t) fun j => (y j.succ).1 - (y 0).1) (sx q) := by
  refine ContinuousOn.integrableOn_compact (isCompact_sx q) ?_
  have hpt : Continuous fun t : Fin q → ℝ => pt (fun j => (y j).1) t := by
    show Continuous fun t : Fin q → ℝ => (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1)
    fun_prop
  have hev : Continuous fun f : HS L N [⋀^Fin q]→L[ℝ] ℝ => f fun j => (y j.succ).1 - (y 0).1 := by
    fun_prop
  exact hev.comp_continuousOn (hω.comp hpt.continuousOn fun t ht => pt_mem_Pos_of_mem_sx y ht)
end PositivityTheory.KB.JoinReconstruction
