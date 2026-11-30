-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.snc_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:47.116632+00:00
-- url     : https://prove2.me/submissions/d37805da-3988-48d0-9457-7625897e0cef

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Theorems.hex_cd.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_mem_iff
import Theorems.hex_bb.hex_21.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_order_eq
import Theorems.hex_90.hex_07.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_prod_opt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
namespace PositivityTheory.UnitarySelfGeneration.CSnc
theorem _root_.solution [CompactSpace X] (hL : IsPotential A L) (hs : IsSection A L s)
    (hloc : ∀ x, ∃ ψ σ mm, Loc A L s W x ψ σ mm) :
    ∃ (n' : ℕ) (m : Fin n' → ℕ) (W' : Fin n' → Set X), IsSNC A L s m W' := by
  classical
  choose ψ σ mm h using hloc
  let ord : Fin n → X → ℕ := fun k y => (σ y k).elim 0 (mm y)
  have hord : ∀ x y k i, y ∈ (ψ x).source → y ∈ W k → σ x k = some i → ord k y = mm x i := by
    intro x y k i hy hW hk
    obtain ⟨j, hj, -⟩ := ((h y).mem_iff (h y).2.1 k).mp hW
    simp only [ord, hj, Option.elim_some]
    exact (h y).order_eq hL hs (h x) (h y).2.1 hy hj hk hW
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y i, mm y i < N := by
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (ψ x).source) (fun x => (ψ x).open_source)
      fun x _ => mem_iUnion.mpr ⟨x, (h x).2.1⟩
    refine ⟨∑ x ∈ T, ∑ i, mm x i + 1, fun y i => Nat.lt_succ_of_le ?_⟩
    by_cases h0 : mm y i = 0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨h1, k, hk⟩ := (h y).2.2.2.2.2.1 i h0
    have hW : y ∈ W k := ((h y).mem_iff (h y).2.1 k).mpr ⟨i, hk, h1⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hT (mem_univ y))
    obtain ⟨j, hj, -⟩ := ((h x).mem_iff hyx k).mp hW
    rw [← hord y y k i (h y).2.1 hW hk, hord x y k j hyx hW hj]
    exact (Finset.single_le_sum (f := mm x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun x => ∑ i, mm x i) (fun _ _ => Nat.zero_le _) hx)
  let E : Fin (n * N) ≃ Fin n × Fin N := finProdFinEquiv.symm
  refine ⟨n * N, fun q => (E q).2, fun q => {y | y ∈ W (E q).1 ∧ ord (E q).1 y = (E q).2}, fun x => ?_⟩
  let τ : Fin (n * N) → Option (Fin e) := fun q => (σ x (E q).1).filter fun i => mm x i = (E q).2
  have hτ : ∀ q i, τ q = some i ↔ σ x (E q).1 = some i ∧ mm x i = (E q).2 := fun q i => by
    simp [τ, Option.filter_eq_some_iff]
  have hinj : ∀ q q' i, τ q = some i → τ q' = some i → q = q' := by
    intro q q' i h1 h2
    rw [hτ] at h1 h2
    exact E.injective (Prod.ext ((h x).2.2.2.1 _ _ i h1.1 h2.1) (Fin.ext (h1.2.symm.trans h2.2)))
  obtain ⟨u, hu, hu0, hE⟩ := (h x).2.2.2.2.2.2
  refine ⟨ψ x, (h x).1, (h x).2.1, (h x).2.2.1, τ, hinj, fun q => ?_, u, hu, hu0, fun y hy => ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨i, hi, h0⟩ := ((h x).mem_iff h3 _).mp h1
      exact ⟨h3, i, (hτ q i).mpr ⟨hi, (hord x y _ i h3 h1 hi).symm.trans h2⟩, h0⟩
    · rintro ⟨h3, i, hi, h0⟩
      rw [hτ] at hi
      have h1 := ((h x).mem_iff h3 _).mpr ⟨i, hi.1, h0⟩
      exact ⟨⟨h1, (hord x y _ i h3 h1 hi.1).trans hi.2⟩, h3⟩
  · rw [hE y hy, ← prod_opt hinj (fun i => ψ x y i ^ mm x i) fun i hi => ?_]
    · congr 1
      refine Finset.prod_congr rfl fun q _ => ?_
      rcases hq : τ q with _ | i
      · rfl
      · simp only [Option.elim_some]
        rw [((hτ q i).mp hq).2]
    · obtain ⟨-, k, hk⟩ := (h x).2.2.2.2.2.1 i fun h0 => hi (by rw [h0, pow_zero])
      exact ⟨E.symm (k, ⟨mm x i, hN x i⟩), (hτ _ i).mpr (by rw [E.apply_symm_apply]; exact ⟨hk, rfl⟩)⟩
end PositivityTheory.UnitarySelfGeneration.CSnc
