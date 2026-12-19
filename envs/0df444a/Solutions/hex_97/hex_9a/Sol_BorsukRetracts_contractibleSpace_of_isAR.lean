-- Prove2me | solution 1 for BorsukRetracts.contractibleSpace_of_isAR
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T03:29:00.548235+00:00
-- url     : https://prove2.me/submissions/99069be7-7b77-4386-8089-3a1d267d4059

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homotopy.Contractible
universe u v
namespace BorsukRetracts
theorem _root_.solution {X : Type u} [TopologicalSpace X] [Nonempty X]
    (hX : IsAR ClassMetrizable.{u} X) :
    ContractibleSpace X := by
  have hmet : TopologicalSpace.PseudoMetrizableSpace X := hX.1.1
  have ht2 : T2Space X := hX.1.2
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- Kuratowski isometric embedding e : X → BoundedContinuousFunction X ℝ
  let eFun : X → BoundedContinuousFunction X ℝ := fun x =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => dist x y - dist x₀ y,
        (continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id)⟩
      (2 * dist x x₀)
      (fun y₁ y₂ => by
        change |(dist x y₁ - dist x₀ y₁) - (dist x y₂ - dist x₀ y₂)| ≤ 2 * dist x x₀
        have h1 : |dist x y₁ - dist x₀ y₁| ≤ dist x x₀ := abs_dist_sub_le x x₀ y₁
        have h2 : |dist x y₂ - dist x₀ y₂| ≤ dist x x₀ := abs_dist_sub_le x x₀ y₂
        have h3 := abs_sub (dist x y₁ - dist x₀ y₁) (dist x y₂ - dist x₀ y₂)
        linarith)
  have he_isom : Isometry eFun := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [BoundedContinuousFunction.dist_eq_iSup]
    apply le_antisymm
    · refine ciSup_le fun y => ?_
      change |((dist x₁ y - dist x₀ y) - (dist x₂ y - dist x₀ y))| ≤ dist x₁ x₂
      rw [sub_sub_sub_cancel_right]
      exact abs_dist_sub_le x₁ x₂ y
    · have hbd : BddAbove (Set.range fun y : X => dist (eFun x₁ y) (eFun x₂ y)) := by
        refine ⟨dist x₁ x₂, ?_⟩
        rintro _ ⟨y, rfl⟩
        change |(dist x₁ y - dist x₀ y) - (dist x₂ y - dist x₀ y)| ≤ dist x₁ x₂
        rw [sub_sub_sub_cancel_right]
        exact abs_dist_sub_le x₁ x₂ y
      calc dist x₁ x₂ = |(dist x₁ x₂ - dist x₀ x₂) - (dist x₂ x₂ - dist x₀ x₂)| := by
            rw [dist_self, sub_sub_sub_cancel_right, sub_zero, abs_of_nonneg dist_nonneg]
        _ = dist (eFun x₁ x₂) (eFun x₂ x₂) := rfl
        _ ≤ ⨆ y : X, dist (eFun x₁ y) (eFun x₂ y) := le_ciSup hbd x₂
  -- Ambient metrizable contractible space Y ⊆ BoundedContinuousFunction X ℝ × ℝ
  let Y : Set (BoundedContinuousFunction X ℝ × ℝ) :=
    {p | 0 ≤ p.2 ∧ (p.2 = 0 → p.1 ∈ Set.range eFun)}
  let e : X → Y := fun x => ⟨(eFun x, 0), ⟨le_refl 0, fun _ => ⟨x, rfl⟩⟩⟩
  have he_emb : Topology.IsEmbedding e := by
    have h1 : Isometry (fun x : X => (eFun x, (0 : ℝ))) := by
      rw [isometry_iff_dist_eq]
      intro x₁ x₂
      simp [Prod.dist_eq, he_isom.dist_eq x₁ x₂]
    exact h1.isEmbedding.codRestrict Y _
  have he_range : Set.range e = {p : Y | p.1.2 = 0} := by
    ext p
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, rfl⟩; rfl
    · intro hp0
      obtain ⟨x, hx⟩ := p.2.2 hp0
      refine ⟨x, Subtype.ext (Prod.ext hx hp0.symm)⟩
  have he_closed : Topology.IsClosedEmbedding e := by
    refine ⟨he_emb, ?_⟩
    rw [he_range]
    exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hY_met : ClassMetrizable.{u} Y := ⟨inferInstance, inferInstance⟩
  obtain ⟨r, hr⟩ := hX.2 Y hY_met e he_closed
  -- Retract back to X via eHomeo.symm ∘ r
  let eHomeo : X ≃ₜ Set.range e := he_emb.toHomeomorph
  let g : C(Y, X) := ⟨fun p => eHomeo.symm (r p), eHomeo.symm.continuous.comp r.continuous⟩
  have hge : ∀ x : X, g (e x) = x := by
    intro x
    change eHomeo.symm (r (e x)) = x
    have hrx : r (e x) = ⟨e x, ⟨x, rfl⟩⟩ := hr ⟨e x, ⟨x, rfl⟩⟩
    rw [hrx]
    exact eHomeo.symm_apply_apply x
  -- Straight-line contraction of Y to apex p₁ = (0, 1)
  let p₁ : Y := ⟨(0, 1), ⟨zero_le_one, fun h => by norm_num at h⟩⟩
  let H_Y : ContinuousMap.Homotopy (ContinuousMap.id Y) (ContinuousMap.const Y p₁) := {
    toFun := fun q =>
      ⟨((1 - (q.1 : ℝ)) • q.2.1.1, (1 - (q.1 : ℝ)) * q.2.1.2 + (q.1 : ℝ)),
        ⟨by
          have h1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
          have h2 : 0 ≤ q.2.1.2 := q.2.2.1
          have h3 : 0 ≤ (q.1 : ℝ) := q.1.2.1
          nlinarith,
         fun h0 => by
          have h1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
          have h2 : 0 ≤ q.2.1.2 := q.2.2.1
          have h3 : 0 ≤ (q.1 : ℝ) := q.1.2.1
          have ht0 : (q.1 : ℝ) = 0 := by nlinarith
          have hs0 : q.2.1.2 = 0 := by nlinarith
          rw [ht0, sub_zero, one_smul]
          exact q.2.2.2 hs0⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
          (continuous_subtype_val.comp continuous_fst)
    map_zero_left := fun p => by
      apply Subtype.ext; apply Prod.ext <;> simp
    map_one_left := fun p => by
      apply Subtype.ext; apply Prod.ext <;> simp [p₁]
  }
  -- Pull back homotopy to X
  let H_X : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X (g p₁)) := {
    toFun := fun q => g (H_Y (q.1, e q.2))
    continuous_toFun := g.continuous.comp (H_Y.continuous.comp (continuous_fst.prodMk (he_emb.continuous.comp continuous_snd)))
    map_zero_left := fun x => by
      change g (H_Y (0, e x)) = x
      rw [H_Y.apply_zero]; exact hge x
    map_one_left := fun x => by
      change g (H_Y (1, e x)) = g p₁
      rw [H_Y.apply_one]; rfl
  }
  exact ⟨⟨ContinuousMap.const X (), ContinuousMap.const Unit (g p₁), ⟨H_X.symm⟩, ⟨ContinuousMap.Homotopy.refl _⟩⟩⟩
end BorsukRetracts
