-- Prove2me | solution 1 for GlobalTheory.CommRepBlocks.coeff_mem_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:09.427269+00:00
-- url     : https://prove2.me/submissions/51791753-a9f0-451c-9fb0-7f9021059791

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
import Theorems.hex_0a.hex_05.Thm_GlobalTheory_CommRepBlocks_coeff_mem_of_scalar_add_nilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))
namespace GlobalTheory.CommRepBlocks
theorem _root_.solution (hS : BlockHyp H S) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (T : G →* Module.End ℂ V)
    (hH : ∀ γ ∈ H, T γ = 1)
    (hc : ∀ (φ : Module.Dual ℂ V) v, Continuous fun s => φ (T s v))
    (φ : Module.Dual ℂ V) (v : V) : (fun s => φ (T s v)) ∈ S := by
  have hcomm' : ∀ s t, Commute (T s) (T t) := fun s t => by
    show T s * T t = T t * T s
    rw [← map_mul, ← map_mul, mul_comm]
  have hcomm : Pairwise fun s t => Commute (T s) (T t) := fun s t _ => hcomm' s t
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun s => T s) hcomm (fun s => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hv : v ∈ ⨆ χ : G → ℂ, ⨅ s, (T s).maxGenEigenspace (χ s) := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => ∀ φ : Module.Dual ℂ V, (fun s => φ (T s v)) ∈ S)
    hv ?_ ?_ ?_ φ
  · intro χ w hw φ
    let W := ⨅ s, (T s).maxGenEigenspace (χ s)
    have hmaps : ∀ s, Set.MapsTo (T s) W W := fun s x hx => by
      simp only [W, SetLike.mem_coe, Submodule.mem_iInf] at hx ⊢
      intro t
      exact Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm' t s) (χ t) (hx t)
    let T' : G →* Module.End ℂ W :=
      { toFun := fun s => (T s).restrict (hmaps s)
        map_one' := by ext x; simp
        map_mul' := by intro s t; ext x; simp only [map_mul, Module.End.mul_apply]; rfl }
    have hT' : ∀ s (x : W), ((T' s x : W) : V) = T s x := fun s x => rfl
    have hnil : ∀ s, IsNilpotent (T' s - algebraMap ℂ (Module.End ℂ W) (χ s)) := by
      intro s
      have hle : W ≤ (T s).maxGenEigenspace (χ s) := iInf_le _ s
      have h0 := (T s).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (χ s)
      have hm : Set.MapsTo (T s - algebraMap ℂ (Module.End ℂ V) (χ s)) W W := fun x hx => by
        have := hmaps s hx
        simp only [SetLike.mem_coe] at this hx ⊢
        simp only [LinearMap.sub_apply, Module.algebraMap_end_apply]
        exact W.sub_mem this (W.smul_mem _ hx)
      have h1 := Module.End.isNilpotent_restrict_of_le (hp := hm) hle h0
      convert h1 using 1
      ext x
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Submodule.coe_sub, Submodule.coe_smul, hT']
      show _ = (T s - algebraMap ℂ (Module.End ℂ V) (χ s)) x
      simp
    have hwS := coeff_mem_of_scalar_add_nilpotent H S hS T' χ hnil
      (fun γ hγ => by ext x; simp [hT', hH γ hγ])
      (fun φ' x => by
        obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ'
        have : (fun s => φ' (T' s x)) = fun s => ψ (T s x) := by
          funext s; rw [← hψ]; rfl
        rw [this]; exact hc ψ x)
      (φ.comp W.subtype) ⟨w, hw⟩
    exact hwS
  · intro φ
    have : (fun s => φ (T s 0)) = 0 := by funext s; simp
    rw [this]; exact S.zero_mem
  · intro x y hx hy φ
    have : (fun s => φ (T s (x + y))) = (fun s => φ (T s x)) + fun s => φ (T s y) := by
      funext s; simp
    rw [this]; exact S.add_mem (hx φ) (hy φ)
end GlobalTheory.CommRepBlocks
