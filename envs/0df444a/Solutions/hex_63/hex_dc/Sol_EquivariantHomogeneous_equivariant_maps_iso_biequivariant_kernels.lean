-- Prove2me | solution 1 for EquivariantHomogeneous.equivariant_maps_iso_biequivariant_kernels
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:50:54.567492+00:00
-- url     : https://prove2.me/submissions/b2a5d48c-1191-4fdb-9010-d7a7393eaabc

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] [Fintype G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂) :
    (∀ κ ∈ kernelsG ρ₁ ρ₂,
      (∀ f ∈ mackey ρ₁, corr κ f ∈ mackey ρ₂) ∧
      ∀ (u : G) (f : G → V₁), f ∈ mackey ρ₁ → corr κ (indG u f) = indG u (corr κ f)) ∧
    ∀ Φ ∈ equivariantMaps ρ₁ ρ₂, ∃! κ : G → V₁ →ₗ[ℝ] V₂, κ ∈ kernelsG ρ₁ ρ₂ ∧
      ∀ f : mackey ρ₁, ((Φ f : mackey ρ₂) : G → V₂) = corr κ (f : G → V₁) := by
  classical
  have commute (J : G → V₁ →ₗ[ℝ] V₂) (u : G) (f : G → V₁) :
      corr J (indG u f) = indG u (corr J f) := by
    funext g
    simpa [corr, indG, mul_assoc] using
      (Equiv.sum_comp (Equiv.mulLeft u) (fun t : G => J (g⁻¹*t) (f (u⁻¹*t)))).symm
  constructor
  · intro J hJ
    refine ⟨?_,fun u f _ => commute J u f⟩
    intro f _ g h
    change (∑ t, J ((g*(h:G))⁻¹*t) (f t)) = ρ₂ h⁻¹ (∑ t, J (g⁻¹*t) (f t))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simpa [mul_assoc,Module.End.one_eq_id] using LinearMap.congr_fun (hJ (g⁻¹*t) 1 h⁻¹) (f t)
  intro Φ hΦ
  let D (g : G) (v : V₁) (t : G) := ∑ h : H₁, if t = g*(h:G) then ρ₁ h⁻¹ v else 0
  have dm (g : G) (v : V₁) : D g v ∈ mackey ρ₁ := by
    intro t k
    change (∑ h : H₁, if t*(k:G) = g*(h:G) then ρ₁ h⁻¹ v else 0) = ρ₁ k⁻¹ (D g v t)
    unfold D
    rw [map_sum]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight k)]
    apply Finset.sum_congr rfl
    intro h _
    by_cases eq : t = g*(h:G) <;> simp [eq,← mul_assoc,apply_ite,Module.End.mul_apply]
  let B (g : G) : V₁ →ₗ[ℝ] mackey ρ₁ :=
    { toFun := fun v => ⟨D g v, dm g v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext t
        change D g (v+w) t = D g v t + D g w t
        unfold D
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro h _
        split <;> simp_all
      map_smul' := by
        intro c v
        apply Subtype.ext
        funext t
        change D g (c • v) t = c • D g v t
        simp [D,Finset.smul_sum,smul_ite] }
  let E : mackey ρ₂ →ₗ[ℝ] V₂ := (LinearMap.proj (1:G)).comp (mackey ρ₂).subtype
  let n : ℝ := Fintype.card H₁
  have hn : n ≠ 0 := by dsimp [n]; positivity
  let K (g : G) := n⁻¹ • (E.comp (Φ.comp (B g)))
  have bleft (u g : G) (v : V₁) :
      (B (u*g) v : G → V₁) = indG u (B g v : G → V₁) := by
    funext t
    simp [B,D,indG,mul_assoc,inv_mul_eq_iff_eq_mul]
  have bright (g : G) (k : H₁) (v : V₁) : B (g*k) v = B g (ρ₁ k v) := by
    apply Subtype.ext
    funext t
    change D (g*k) v t = D g (ρ₁ k v) t
    unfold D
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft k)]
    apply Finset.sum_congr rfl
    intro h _
    simp [mul_assoc,← Module.End.mul_apply,← map_mul]
  have evalK (g : G) (v : V₁) : K g v = n⁻¹ • ((Φ (B g v) : mackey ρ₂) : G → V₂) 1 := rfl
  have kg : K ∈ kernelsG ρ₁ ρ₂ := by
    intro g k h
    ext v
    simp only [LinearMap.comp_apply,evalK,bright]
    have eq := congrFun (hΦ (h:G) _ _ (bleft h g (ρ₁ k v))) 1
    simp only [indG,mul_one] at eq
    rw [eq]
    have m := (Φ (B g (ρ₁ k v))).property 1 h⁻¹
    simpa using congrArg (n⁻¹ • ·) m
  have decomp (f : mackey ρ₁) : (∑ g, B g ((f : G → V₁) g)) = n • f := by
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply]
    change (∑ g, ∑ h : H₁, if t = g*(h:G) then ρ₁ h⁻¹ ((f : G → V₁) g) else 0) = _
    rw [Finset.sum_comm]
    have cond (g : G) (h : H₁) : t = g*(h:G) ↔ g = t*(h:G)⁻¹ := by rw [eq_mul_inv_iff_mul_eq]; exact eq_comm
    simp_rw [cond]
    have term (h : H₁) : ρ₁ h⁻¹ ((f : G → V₁) (t*(h:G)⁻¹)) = (f : G → V₁) t := by
      simpa using (f.property (t*(h:G)⁻¹) h).symm
    simp [term,n,Nat.cast_smul_eq_nsmul]
  have atOne (f : mackey ρ₁) : ((Φ f : mackey ρ₂) : G → V₂) 1 = corr K (f : G → V₁) 1 := by
    change E (Φ f) = _
    simp only [corr, inv_one,one_mul,evalK,← Finset.smul_sum]
    change _ = n⁻¹ • ∑ g, (E.comp Φ) (B g ((f : G → V₁) g))
    rw [← map_sum,decomp,map_smul,inv_smul_smul₀ hn]
    rfl
  refine ⟨K,⟨kg,?_⟩,?_⟩
  · intro f
    funext g
    let q : mackey ρ₁ := ⟨indG g⁻¹ (f : G → V₁),by
      intro t h
      simpa [indG,mul_assoc] using f.property (g*t) h⟩
    have eq := congrFun (hΦ g⁻¹ f q rfl) 1
    have ec := congrFun (commute K g⁻¹ (f : G → V₁)) 1
    simpa [indG] using eq.symm.trans ((atOne q).trans ec)
  · rintro J ⟨hj,hrep⟩
    funext g
    ext v
    have eq := congrFun (hrep (B g v)) 1
    have recover : corr J (B g v : G → V₁) 1 = n • J g v := by
      change (∑ t, J (1⁻¹*t) (D g v t)) = _
      simp only [inv_one,one_mul,D,map_sum]
      rw [Finset.sum_comm]
      simp only [apply_ite,map_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      have term (h : H₁) : J (g*h) (ρ₁ h⁻¹ v) = J g v := by
        have hh := LinearMap.congr_fun (hj g h 1) (ρ₁ h⁻¹ v)
        simpa [← Module.End.mul_apply,← map_mul] using hh
      simp [term,n,Nat.cast_smul_eq_nsmul]
    rw [evalK,eq,recover,inv_smul_smul₀ hn]

end EquivariantHomogeneous
