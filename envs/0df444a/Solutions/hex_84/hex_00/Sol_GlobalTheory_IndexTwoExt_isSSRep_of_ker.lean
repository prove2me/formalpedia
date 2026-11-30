-- Prove2me | solution 1 for GlobalTheory.IndexTwoExt.isSSRep_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:32:45.52062+00:00
-- url     : https://prove2.me/submissions/1a80b0bf-b137-41e0-a769-b46e0b89c7af

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_TraceConj_colRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace GlobalTheory.IndexTwoExt
namespace _root_.GlobalTheory.IndexTwoExt
theorem _root_.solution [CharZero k] (η : Γ →* ℤˣ) (t : Γ)
    (ht : η t = -1) (ρ : Γ →* GL (Fin n) k)
    (hρ : _root_.Formalism.MainNotions.N.IsSSRep (ρ.comp η.ker.subtype)) : _root_.Formalism.MainNotions.N.IsSSRep ρ := by
  intro W hW
  set σ := _root_.GlobalTheory.TraceConj.colRep ρ with hσdef
  have hσ : ∀ g v, σ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v := fun g v => by
    rw [hσdef, _root_.GlobalTheory.TraceConj.colRep_apply, Matrix.toLin'_apply]
  have hWσ : ∀ g, ∀ v ∈ W, σ g v ∈ W := fun g v hv => by rw [hσ]; exact hW g v hv
  obtain ⟨W', hW', hc⟩ := hρ W (fun h v hv => hW h v hv)
  set p : Module.End k (Fin n → k) := W.subtype ∘ₗ W.linearProjOfIsCompl W' hc with hpdef
  have hp1 : ∀ v, p v ∈ W := fun v => by simp [hpdef]
  have hpW : ∀ v ∈ W, p v = v := fun v hv => by
    simp only [hpdef, LinearMap.comp_apply, Submodule.subtype_apply]
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hc ⟨v, hv⟩)
  have hpW' : ∀ v ∈ W', p v = 0 := fun v hv => by
    simp only [hpdef, LinearMap.comp_apply, Submodule.subtype_apply]
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hc ⟨v, hv⟩)
  have hpc : ∀ g, η g = 1 → Commute (σ g) p := by
    intro g hg
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
    have hz' : σ g z ∈ W' := by rw [hσ]; exact hW' ⟨g, hg⟩ z hz
    simp only [Module.End.mul_apply, map_add, hpW y hy, hpW' z hz, hpW _ (hWσ g y hy),
      hpW' _ hz', add_zero, map_zero]
  have hconj : ∀ g, η (t⁻¹ * g * t) = η g := fun g => by
    rw [map_mul, map_mul, map_inv, mul_comm (η t)⁻¹ (η g), inv_mul_cancel_right]
  have htt : η (t * t) = 1 := by rw [map_mul, ht, neg_mul_neg, one_mul]
  have h3 : σ t⁻¹ * σ t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h4 : σ t * σ t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  set q : Module.End k (Fin n → k) := (2⁻¹ : k) • (p + σ t * p * σ t⁻¹) with hqdef
  have hqH : ∀ h, η h = 1 → Commute (σ h) q := by
    intro h hh
    refine (Commute.add_right (hpc h hh) ?_).smul_right _
    have e1 : σ h * σ t = σ t * σ (t⁻¹ * h * t) := by
      rw [← map_mul, ← map_mul]; congr 1; group
    have e2 : σ t⁻¹ * σ h = σ (t⁻¹ * h * t) * σ t⁻¹ := by
      rw [← map_mul, ← map_mul]; congr 1; group
    have h' : η (t⁻¹ * h * t) = 1 := by rw [hconj, hh]
    show σ h * (σ t * p * σ t⁻¹) = σ t * p * σ t⁻¹ * σ h
    calc σ h * (σ t * p * σ t⁻¹) = (σ h * σ t) * p * σ t⁻¹ := by simp only [mul_assoc]
      _ = σ t * (σ (t⁻¹ * h * t) * p) * σ t⁻¹ := by rw [e1]; simp only [mul_assoc]
      _ = σ t * (p * σ (t⁻¹ * h * t)) * σ t⁻¹ := by rw [(hpc _ h').eq]
      _ = σ t * p * (σ (t⁻¹ * h * t) * σ t⁻¹) := by simp only [mul_assoc]
      _ = σ t * p * σ t⁻¹ * σ h := by rw [← e2]; simp only [mul_assoc]
  have hqt : Commute (σ t) q := by
    refine Commute.smul_right ?_ _
    have h2 := (hpc (t * t) htt).eq
    rw [map_mul] at h2
    show σ t * (p + σ t * p * σ t⁻¹) = (p + σ t * p * σ t⁻¹) * σ t
    rw [mul_add, add_mul, add_comm (p * σ t)]
    congr 1
    · rw [mul_assoc, h3, mul_one]
    · calc σ t * (σ t * p * σ t⁻¹) = (σ t * σ t * p) * σ t⁻¹ := by simp only [mul_assoc]
        _ = p * σ t * (σ t * σ t⁻¹) := by rw [h2]; simp only [mul_assoc]
        _ = p * σ t := by rw [h4, mul_one]
  have hqc : ∀ g, Commute (σ g) q := by
    intro g
    rcases Int.units_eq_one_or (η g) with hg | hg
    · exact hqH g hg
    · have h1 : η (t⁻¹ * g) = 1 := by
        rw [map_mul, map_inv, ht, hg, Int.units_inv_eq_self, neg_mul_neg, one_mul]
      have e : σ g = σ t * σ (t⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
      rw [e]
      exact hqt.mul_left (hqH _ h1)
  have hproj : LinearMap.IsProj W q := by
    constructor
    · intro v
      simp only [hqdef, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
      exact W.smul_mem _ (W.add_mem (hp1 v) (hWσ t _ (hp1 _)))
    · intro v hv
      simp only [hqdef, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
      rw [hpW v hv, hpW _ (hWσ _ v hv), ← Module.End.mul_apply, h4, Module.End.one_apply,
        ← two_smul k v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨LinearMap.ker q, fun g v hv => ?_, hproj.isCompl⟩
  rw [← hσ, LinearMap.mem_ker]
  have := LinearMap.congr_fun (hqc g).eq v
  simp only [Module.End.mul_apply] at this
  rw [← this, LinearMap.mem_ker.1 hv, map_zero]
end _root_.GlobalTheory.IndexTwoExt
end GlobalTheory.IndexTwoExt
