-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_dep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:38:58.702736+00:00
-- url     : https://prove2.me/submissions/5d964070-2c76-4e58-981e-c2ab7b0fff4b

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
private theorem prim_lemma (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ θ : Ω, IntermediateField.adjoin K {θ} = E := by
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E Ω
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  refine ⟨(α : Ω), ?_⟩
  simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
    congr_arg IntermediateField.lift hα
private theorem algEquiv_eq_on_adjoin_of_eq_generator (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (σ τ : Ω ≃ₐ[K] Ω) (θ x : Ω) (hx : x ∈ IntermediateField.adjoin K {θ}) (h : σ θ = τ θ) :
    σ x = τ x := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ)] at hx
  have hle : Algebra.adjoin K {θ} ≤ AlgHom.equalizer (σ : Ω →ₐ[K] Ω) (τ : Ω →ₐ[K] Ω) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
  exact hle hx
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ) (φ : GlobalTheory.EtC.GalSec.LCRing K Ω k), ∃ θ : Ω, GlobalTheory.EtC.GalSec.Tens.DependsOn K Ω k θ φ := by
  intro K Ω _ _ _ _ k φ
  classical
  have hinv : ∃ V ∈ nhds (1 : Fin k → (Ω ≃ₐ[K] Ω)), ∀ g v, v ∈ V → φ (g * v) = φ g := by
    have hfin : (Set.range φ).Finite := φ.range_finite
    have hV : ∀ a, ∃ V ∈ nhds (1 : Fin k → (Ω ≃ₐ[K] Ω)), ∀ x v, φ x = a → v ∈ V → φ (x * v) = a := by
      intro a
      have hc := φ.isLocallyConstant.isClopen_fiber a
      obtain ⟨V, hV1, hV2⟩ := compact_open_separated_mul_right hc.isClosed.isCompact hc.isOpen subset_rfl
      exact ⟨V, hV1, fun x v hx hv => hV2 (Set.mul_mem_mul hx hv)⟩
    choose V hV1 hV2 using hV
    refine ⟨⋂ a ∈ Set.range φ, V a, (Filter.biInter_mem hfin).mpr fun a _ => hV1 a, ?_⟩
    intro g v hv
    have hv' : v ∈ V (φ g) := Set.mem_iInter₂.mp hv (φ g) ⟨g, rfl⟩
    exact hV2 (φ g) g v rfl hv'
  obtain ⟨V, hV, hφV⟩ := hinv
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, hIt⟩ := hV
  have hW : (⋂ i, t i) ∈ nhds (1 : Ω ≃ₐ[K] Ω) := Filter.iInter_mem.mpr fun i => by simpa using ht i
  obtain ⟨E, hE, hEW⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp hW
  obtain ⟨θ, hθ⟩ := prim_lemma K Ω E
  refine ⟨θ, fun g g' h => ?_⟩
  have hu : ∀ i, (g i)⁻¹ * g' i ∈ ⋂ i, t i := by
    intro i
    refine hEW ((IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx => ?_)
    rw [← hθ] at hx
    have hx' := algEquiv_eq_on_adjoin_of_eq_generator K Ω (g' i) (g i) θ x hx (h i).symm
    rw [AlgEquiv.mul_apply, hx', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have hmem : (fun i => (g i)⁻¹ * g' i) ∈ V := hIt fun i _ => Set.mem_iInter.mp (hu i) i
  have hg : g * (fun i => (g i)⁻¹ * g' i) = g' := by
    funext i; simp only [Pi.mul_apply, mul_inv_cancel_left]
  have := hφV g _ hmem
  rw [hg] at this
  exact this.symm
end GlobalTheory.EtC.GalSec.Tens
