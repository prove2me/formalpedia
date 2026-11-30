-- Prove2me | solution 1 for EquivariantHomogeneous.convolution_is_all_you_need
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:46:06.055203+00:00
-- url     : https://prove2.me/submissions/d9e62612-a0f3-497d-a8fc-6cbd5a5438e6

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] [Fintype G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂)
    (Φ : mackey ρ₁ →ₗ[ℝ] mackey ρ₂) (hΦ : Φ ∈ equivariantMaps ρ₁ ρ₂) :
    ∃ κ : G → V₁ →ₗ[ℝ] V₂,
      ∀ f : mackey ρ₁, ((Φ f : mackey ρ₂) : G → V₂) = corr κ (f : G → V₁) := by
  classical
  obtain ⟨P,hP⟩ := (mackey ρ₁).subtype.exists_leftInverse_of_injective (mackey ρ₁).ker_subtype
  let L : (G → V₁) →ₗ[ℝ] V₂ :=
    (LinearMap.proj (1:G)).comp ((mackey ρ₂).subtype.comp (Φ.comp P))
  let K (u : G) : V₁ →ₗ[ℝ] V₂ := L.comp (LinearMap.single ℝ (fun _ : G => V₁) u)
  have hL (f : mackey ρ₁) : L (f : G → V₁) = ((Φ f : mackey ρ₂) : G → V₂) 1 := by
    have eq : P (f : G → V₁) = f := LinearMap.congr_fun hP f
    change ((Φ (P (f : G → V₁)) : mackey ρ₂) : G → V₂) 1 = _
    rw [eq]
  have split (v : G → V₁) : L v = ∑ u, K u (v u) := by
    calc
      L v = L (∑ u, Pi.single u (v u)) := congrArg L (Finset.univ_sum_single v).symm
      _ = _ := by rw [map_sum]; rfl
  refine ⟨K,?_⟩
  intro f
  funext g
  let v : G → V₁ := indG g⁻¹ (f : G → V₁)
  have mem : v ∈ mackey ρ₁ := by
    intro a h
    simpa [v, indG, mul_assoc] using f.property (g*a) h
  let q : mackey ρ₁ := ⟨v,mem⟩
  have eq := congrFun (hΦ g⁻¹ f q rfl) (1:G)
  change ((Φ q : mackey ρ₂) : G → V₂) 1 = _ at eq
  calc
    ((Φ f : mackey ρ₂) : G → V₂) g = ((Φ q : mackey ρ₂) : G → V₂) 1 := by simpa [indG] using eq.symm
    _ = L v := (hL q).symm
    _ = ∑ u, K u (v u) := split v
    _ = corr K (f : G → V₁) g := by
      unfold corr
      simpa [v,indG, mul_assoc] using
        Equiv.sum_comp (Equiv.mulLeft g) (fun t : G => K (g⁻¹ * t) ((f : G → V₁) t))

end EquivariantHomogeneous
