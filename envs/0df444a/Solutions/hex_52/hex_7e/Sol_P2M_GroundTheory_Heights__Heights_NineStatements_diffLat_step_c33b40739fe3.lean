-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:44.569484+00:00
-- url     : https://prove2.me/submissions/ab6cf88d-561a-4838-a3b4-1aadf0f79a99

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
import Theorems.hex_21.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c
import Theorems.hex_2e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_span_singleton_toAddSubgroup_4816b774e696
import Theorems.hex_fe.hex_42.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_map_toAddSubgroup__e3ac20c38860
import Theorems.hex_c3.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_relIndex_mul_ideal_fddb6054fc2b
import Theorems.hex_23.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (s : Em →+* K) (P : Submodule (𝓞 Em) (Fin N → Em)) (x : Fin N → Em)
    (hP : P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ≠ 0) :
    letI : Algebra Em K := s.toAlgebra
    (diffLat s P).toAddSubgroup.relIndex (diffLat s (P ⊔ Submodule.span (𝓞 Em) {x})).toAddSubgroup ≤
      P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ^ Module.finrank Em K := by
  let _ : Algebra Em K := s.toAlgebra
  let g : 𝓞 Em →ₗ[𝓞 Em] (Fin N → Em) := LinearMap.toSpanSingleton (𝓞 Em) _ x
  let f : 𝓞 K →ₗ[𝓞 K] (Fin N → K) := LinearMap.toSpanSingleton (𝓞 K) _ (fun i => s (x i))
  let b : Ideal (𝓞 Em) := P.comap g
  have hPQ : P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup = Ideal.absNorm b := by
    rw [Submodule.sup_toAddSubgroup, span_singleton_toAddSubgroup, AddSubgroup.relIndex_sup_left,
      ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right, Ideal.absNorm_eq_index]
    rfl
  have hXQ : diffLat s (P ⊔ Submodule.span (𝓞 Em) {x}) =
      diffLat s P ⊔ Submodule.map f (extDifferent s) := by
    apply le_antisymm
    · rw [diffLat, Submodule.span_le]
      rintro _ ⟨u, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hq
      have e : (fun i => s (((y : Em) • (p + c • x)) i)) =
          (fun i => s (((y : Em) • p) i)) + f (RingOfIntegers.mapRingHom s (y * c)) := by
        funext i
        simp [f, Algebra.smul_def, mul_add, mul_assoc]
      show (fun i => s (((y : Em) • (p + c • x)) i)) ∈ _
      rw [e]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, ⟨y, hy, p, hp, rfl⟩, rfl⟩)
        (Submodule.mem_map_of_mem (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right c _ hy)))
    · refine sup_le (diffLat_mono s le_sup_left) ?_
      rw [Submodule.map_le_iff_le_comap, extDifferent, Ideal.map_le_iff_le_comap]
      intro y hy
      simp only [Ideal.mem_comap, Submodule.mem_comap, f, LinearMap.toSpanSingleton_apply]
      apply Submodule.subset_span
      refine ⟨(y : Em) • x, ⟨y, hy, x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), rfl⟩, ?_⟩
      funext i
      simp [Algebra.smul_def]
  have h1 : (diffLat s P).toAddSubgroup.relIndex (diffLat s (P ⊔ Submodule.span (𝓞 Em) {x})).toAddSubgroup =
      ((diffLat s P).toAddSubgroup.comap f.toAddMonoidHom).relIndex (extDifferent s).toAddSubgroup := by
    rw [hXQ, Submodule.sup_toAddSubgroup, map_toAddSubgroup', AddSubgroup.relIndex_sup_left,
      AddSubgroup.relIndex_comap]
  have h2 : extDifferent s * b.map (RingOfIntegers.mapRingHom s) ≤ (diffLat s P).comap f := by
    rw [extDifferent, ← Ideal.map_mul, Ideal.map_le_iff_le_comap]
    refine Ideal.mul_le.2 fun y hy c hc => ?_
    have hc' : c • x ∈ P := hc
    simp only [Ideal.mem_comap, Submodule.mem_comap, f, LinearMap.toSpanSingleton_apply]
    apply Submodule.subset_span
    refine ⟨(y : Em) • (c • x), ⟨y, hy, c • x, hc', rfl⟩, ?_⟩
    funext i
    simp [Algebra.smul_def, mul_assoc]
  have hD : Ideal.absNorm (extDifferent s) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact extDifferent_ne_bot s
  have h3 : (extDifferent s * b.map (RingOfIntegers.mapRingHom s)).toAddSubgroup.relIndex
      (extDifferent s).toAddSubgroup = Ideal.absNorm (b.map (RingOfIntegers.mapRingHom s)) := by
    exact relIndex_mul_ideal _ _ hD
  have h4 := absNorm_map_mapRingHom s b
  rw [h1, hPQ, ← h4, ← h3]
  refine AddSubgroup.relIndex_le_of_le_left (fun z hz => h2 hz) ?_
  rw [h3, h4]
  exact pow_ne_zero _ (hPQ ▸ hP)
end GroundTheory.Heights₂.Heights.NineStatements
