-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.srLift_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:05.667272+00:00
-- url     : https://prove2.me/submissions/24663516-c5ce-43af-a6ee-de79ab6910e2

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
import Theorems.hex_3d.hex_12.Thm_Formalism_L2_SG_Pf_SRL_exists_isCompl_mem
import Theorems.hex_46.hex_a8.Thm_Formalism_L2_SG_Pf_SRL_exists_isCompl_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {k : Type*} [Field k] {n : ℕ}
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (K : Submodule k (Fin (n + 1) → k))
    (hA : ∀ i, A i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hK : ∀ v, ∃ x, v - A *ᵥ x ∈ K) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) k, (∀ j, (fun i => H i j) ∈ K) ∧ (∀ i, H i (Fin.last n) = 0) ∧
      (A + H).det ≠ 0 := by
  classical
  have he : A *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1 := by
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hA]
  have hRK : LinearMap.range A.mulVecLin ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, hx⟩ := hK v
    rw [show v = A *ᵥ x + (v - A *ᵥ x) by abel]
    exact Submodule.add_mem_sup (LinearMap.mem_range.2 ⟨x, Matrix.mulVecLin_apply A x⟩) hx
  obtain ⟨W, hW, hWK⟩ := exists_isCompl_le hRK
  have hdisj : Disjoint (LinearMap.ker A.mulVecLin) (k ∙ (Pi.single (Fin.last n) 1 : Fin (n + 1) → k)) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    rw [LinearMap.mem_ker, map_smul, Matrix.mulVecLin_apply, he] at hx1
    exact hx1
  obtain ⟨C, hC, heC⟩ := exists_isCompl_mem hdisj
  have hdim : finrank k (LinearMap.ker A.mulVecLin) = finrank k W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := Submodule.finrank_add_eq_of_isCompl hW
    omega
  let φ := LinearEquiv.ofFinrankEq _ _ hdim
  let h : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k) :=
    W.subtype ∘ₗ φ.toLinearMap ∘ₗ (LinearMap.ker A.mulVecLin).projectionOnto C hC
  have hHv : ∀ v, LinearMap.toMatrix' h *ᵥ v = h v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  refine ⟨LinearMap.toMatrix' h, fun j => ?_, fun i => ?_, ?_⟩
  · have hc : (fun i => LinearMap.toMatrix' h i j) = h (Pi.single j 1) := by
      funext i
      rw [LinearMap.toMatrix'_apply]
    rw [hc]
    exact hWK (φ _).2
  · have h0 : (LinearMap.ker A.mulVecLin).projectionOnto C hC (Pi.single (Fin.last n) 1) = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hC ⟨_, heC⟩
    rw [LinearMap.toMatrix'_apply]
    simp [h, h0]
  · intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv0
    rw [Matrix.add_mulVec, hHv] at hv
    have hvt : v ∈ LinearMap.ker A.mulVecLin ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨x, hx, c, hc, rfl⟩ := Submodule.mem_sup.1 hvt
    have hfx : A *ᵥ x = 0 := by
      rw [← Matrix.mulVecLin_apply]
      exact LinearMap.mem_ker.1 hx
    have hproj : (LinearMap.ker A.mulVecLin).projectionOnto C hC (x + c) = ⟨x, hx⟩ := by
      rw [map_add, Submodule.linearProjOfIsCompl_apply_left hC ⟨x, hx⟩,
        Submodule.linearProjOfIsCompl_apply_right hC ⟨c, hc⟩, add_zero]
    have hv' : A *ᵥ c + (φ ⟨x, hx⟩ : Fin (n + 1) → k) = 0 := by
      have e : h (x + c) = (φ ⟨x, hx⟩ : Fin (n + 1) → k) := by
        simp only [h, LinearMap.comp_apply, hproj]
        rfl
      rw [Matrix.mulVec_add, hfx, zero_add, e] at hv
      exact hv
    have hz : A *ᵥ c = 0 := by
      refine Submodule.disjoint_def.1 hW.disjoint _
        (LinearMap.mem_range.2 ⟨c, Matrix.mulVecLin_apply A c⟩) ?_
      rw [eq_neg_of_add_eq_zero_left hv']
      exact W.neg_mem (φ _).2
    have hφ : φ ⟨x, hx⟩ = 0 := by
      rw [hz, zero_add] at hv'
      exact Subtype.ext hv'
    have hx0 : x = 0 := by
      have := congrArg Subtype.val (φ.map_eq_zero_iff.1 hφ)
      simpa using this
    have hc0 : c = 0 := Submodule.disjoint_def.1 hC.disjoint c
      (LinearMap.mem_ker.2 (by rw [Matrix.mulVecLin_apply]; exact hz)) hc
    rw [hx0, hc0, add_zero]
end Formalism.L2.SG.Pf.SRL
