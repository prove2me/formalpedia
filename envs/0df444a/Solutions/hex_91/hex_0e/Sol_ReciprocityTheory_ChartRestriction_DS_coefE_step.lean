-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefE_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:21.823801+00:00
-- url     : https://prove2.me/submissions/5bde686f-03a8-4d46-b431-8e56621c2d12

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Theorems.hex_6c.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_tensGrp_mul
import Theorems.hex_69.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_coefLam_apply
import Theorems.hex_18.hex_4a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_coefE___pow_8e1cd4cc143f
import Theorems.hex_6f.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_coefD_taylor
import Theorems.hex_4a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_hasSum_orbit_of_bound
import Theorems.hex_7e.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_rq_exp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
open scoped Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Rep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
private theorem actM_pow_apply_mem_genSub {M : Type*} [AddCommGroup M] [Module ℂ M]
    {E : Fin n → Fin n → Module.End ℂ M} {S : Submodule ℂ M} (X : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    {v : M} (hv : v ∈ genSub E S) : ((actM E X) ^ m) v ∈ genSub E S := by
  have hE : ∀ a b, ∀ w ∈ genSub E S, E a b w ∈ genSub E S := by
    intro a b w hw
    simp only [genSub, Submodule.mem_sInf, Set.mem_setOf_eq] at hw ⊢
    intro T hT
    exact hT.2 a b w (hw T hT)
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    simp only [actM, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hE a b _ ih)
end Rep
section Propag
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
end Propag
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V V' : Submodule ℂ D} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {r₀ : ℝ}
    (hg : CoefGood E V X r₀) (hg' : CoefGood E V' X r₀) {ι : D →ₗ[ℂ] (Fin n → D)}
    (hι1 : ∀ x ∈ genSub E V', ι x ∈ tensSub (genSub E V))
    (hιE : ∀ a b, ∀ x ∈ genSub E V', ι (E a b x) = tensF dual E a b (ι x))
    (f : Fin n → D) (z : D) {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ UJset ε)
    (hQ : CoefQ dual σ E V' ι f z h) {s : ℝ} (hs : |s| < r₀) :
    CoefQ dual σ E V' ι f z (h * NormedSpace.exp ((s : ℂ) • X)) := by
  intro y hy
  have he : NormedSpace.exp ((s : ℂ) • X) ∈ UJset ε := rq_exp_mem ε X hX s

  have hL : HasSum (fun m : ℕ => (s : ℂ) ^ m / (m.factorial : ℂ) *
      coefLam dual σ h (fun c => ((f c : D) : H))
        (fun c => ((((actM (tensF dual E) X) ^ m) (ι y) c : D) : H)))
      (coefLam dual σ h (fun c => ((f c : D) : H))
        (coefTG dual σ (NormedSpace.exp ((s : ℂ) • X)) (fun d => ((ι y d : D) : H)))) := by
    apply coefD_taylor dual hσ hD hX
    intro d
    have hyd : ι y d ∈ genSub E V := by
      have := hι1 y hy
      simp only [tensSub, Submodule.mem_pi] at this
      exact this d (Set.mem_univ d)
    obtain ⟨a, ha, hsum⟩ := hg _ hyd
    exact ⟨a, ha, hsum s hs⟩

  obtain ⟨a', ha', hsum'⟩ := hg' y hy
  have hR0 := hasSum_orbit_of_bound hσ hD hX y a' ha' 0 s (by simpa using hsum' s hs)
  have h1 : σ (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) = 1 := by
    simp [NormedSpace.exp_zero, hσ.1.1]
  simp only [h1, ContinuousLinearMap.one_apply] at hR0
  have hR := ((innerSL ℂ ((z : D) : H)).comp (σ h)).hasSum hR0
  have hterms : (fun m : ℕ => (s : ℂ) ^ m / (m.factorial : ℂ) *
      coefLam dual σ h (fun c => ((f c : D) : H))
        (fun c => ((((actM (tensF dual E) X) ^ m) (ι y) c : D) : H))) =
      fun m : ℕ => ((innerSL ℂ ((z : D) : H)).comp (σ h))
        ((((s - 0) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • ((((actM E X) ^ m) y : D) : H)) := by
    funext m
    rw [← coefE_ι_pow dual hιE X m hy, coefLam_apply,
      hQ _ (actM_pow_apply_mem_genSub X m hy)]
    simp [inner_smul_right]
  rw [hterms] at hL
  have key := hL.unique hR
  rw [coefLam_apply, ← coefE_tensGrp_mul dual hσ hh he] at key
  rw [hσ.1.2 h hh _ he]
  simpa using key
end ReciprocityTheory.ChartRestriction.DS
