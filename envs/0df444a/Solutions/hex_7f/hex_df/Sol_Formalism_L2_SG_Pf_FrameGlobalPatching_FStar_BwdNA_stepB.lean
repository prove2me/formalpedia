-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.stepB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:29.460147+00:00
-- url     : https://prove2.me/submissions/40b04b60-0a93-45d1-892b-492f4241260d

import Mathlib
import Definitions.hex_9f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNB
import Definitions.hex_83.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNC
import Theorems.hex_f2.hex_85.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_X_le_orth
import Theorems.hex_2d.hex_57.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372
import Theorems.hex_e1.hex_48.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_coe_ne_zero
import Theorems.hex_b4.hex_05.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_ext_lat
import Theorems.hex_51.hex_dd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_glift
import Theorems.hex_07.hex_48.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_int_smul_mem
import Theorems.hex_c6.hex_46.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_oSmul
import Theorems.hex_19.hex_7b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_sd_int
import Theorems.hex_87.hex_d6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
theorem _root_.solution (X : Submodule E S.V) (hXiso : ∀ x ∈ X, ∀ y ∈ X, S.hT x y = 0) (z : S.V) (hzX : z ∈ orth S X)
    (Λ Λ₂ : Submodule (𝓞 E) S.V) (hΛ₂ : Submodule.IsLattice E Λ₂) (hSD₂ : SD S Λ₂)
    (hX : ∀ x ∈ X, x ∈ Λ₂ → x ∈ Λ) (hz : z ∈ Λ) (hz₂ : z ∈ Λ₂)
    (hL : ∀ x ∈ Λ₂, x ∈ orth S X → ∃ y ∈ Λ, y - x ∈ X)
    (hy : ∃ y ∈ Λ₂, y ∈ orth S X ∧ S.hT y z = 1) :
    ∃ A : orth S X →ₗ[E] S.V, (∀ u, A u ∈ X) ∧ (∀ u : orth S X, (u : S.V) ∈ X → A u = 0) ∧
      A ⟨z, hzX⟩ = 0 ∧ ∀ (x : S.V) (hx : x ∈ orth S X), x ∈ Λ₂ → x + A ⟨x, hx⟩ ∈ Λ := by
  classical
  obtain ⟨y, hyΛ, hyX, hyz⟩ := hy
  let M₂ : Submodule (𝓞 E) S.V := Λ₂ ⊓ (orth S X).restrictScalars (𝓞 E)
  have hM₂fg : M₂.FG := Submodule.FG.of_le hΛ₂.fg inf_le_left
  have hXo := X_le_orth S X hXiso
  obtain ⟨δ, hδX, hδ0, hδΛ⟩ := glift S M₂ Λ hM₂fg X X (fun x hx hxX => hX x hxX hx.1)
    (fun x hx => hL x hx.1 hx.2)
  let z₂ : M₂ := ⟨z, hz₂, hzX⟩
  let κ : M₂ →ₗ[𝓞 E] E := ((S.hT y).restrictScalars (𝓞 E)) ∘ₗ M₂.subtype
  let δ' : M₂ →ₗ[𝓞 E] S.V := δ - κ.smulRight (δ z₂)
  have hδ'app : ∀ m, δ' m = δ m - S.hT y m • δ z₂ := fun m => rfl
  have hδ'X : ∀ m, δ' m ∈ X := fun m => by
    rw [hδ'app]; exact X.sub_mem (hδX m) (X.smul_mem _ (hδX z₂))
  have hδ'0 : ∀ m : M₂, (m : S.V) ∈ X → δ' m = 0 := fun m hm => by
    rw [hδ'app, hδ0 m hm, orth_X' S hyX hm, zero_smul, sub_zero]
  have hδ'z : δ' z₂ = 0 := by
    rw [hδ'app]; show δ z₂ - S.hT y z • δ z₂ = 0; rw [hyz, one_smul, sub_self]
  have hδzΛ : δ z₂ ∈ Λ := by
    have := Λ.sub_mem (hδΛ z₂) hz
    have e : (z₂ : S.V) + δ z₂ - z = δ z₂ := by show z + δ z₂ - z = δ z₂; abel
    rwa [e] at this
  have hδ'Λ : ∀ m : M₂, (m : S.V) + δ' m ∈ Λ := fun m => by
    rw [hδ'app, ← add_sub_assoc]
    exact Λ.sub_mem (hδΛ m) (int_smul_mem (sd_int hSD₂ m.2.1 hyΛ) hδzΛ)
  have hfull : ∀ u ∈ orth S X, ∃ d : 𝓞 E, d ≠ 0 ∧ d • u ∈ M₂ := fun u hu => by
    obtain ⟨d, hd, hdu⟩ := PI.UnitaryGroupMassFormula.BetaLUniq.exists_smul_mem S Λ₂ hΛ₂ u
    exact ⟨d, hd, hdu, by show d • u ∈ orth S X; rw [oSmul]; exact (orth S X).smul_mem _ hu⟩
  obtain ⟨A, hA⟩ := ext_lat S (W := S.V) (orth S X) M₂ (fun x hx => hx.2) hfull δ'
  have hscale : ∀ u : orth S X, ∃ d : 𝓞 E, d ≠ 0 ∧ ∃ hm : ((d : E) • (u : S.V)) ∈ M₂,
      (d : E) • A u = δ' ⟨_, hm⟩ := fun u => by
    obtain ⟨d, hd, hdu⟩ := hfull u u.2
    rw [oSmul] at hdu
    refine ⟨d, hd, hdu, ?_⟩
    rw [← map_smul, ← hA _ hdu]
    rfl
  refine ⟨A, fun u => ?_, fun u hu => ?_, ?_, fun x hx hxΛ => ?_⟩
  · obtain ⟨d, hd, hm, he⟩ := hscale u
    have h1 : (d : E) • A u ∈ X := by rw [he]; exact hδ'X _
    have h2 := X.smul_mem ((d : E)⁻¹) h1
    rwa [smul_smul, inv_mul_cancel₀ (coe_ne_zero hd), one_smul] at h2
  · obtain ⟨d, hd, hm, he⟩ := hscale u
    rw [hδ'0 _ (X.smul_mem _ hu)] at he
    exact (smul_eq_zero.1 he).resolve_left (coe_ne_zero hd)
  · rw [hA z ⟨hz₂, hzX⟩]; exact hδ'z
  · rw [hA x ⟨hxΛ, hx⟩]; exact hδ'Λ ⟨x, hxΛ, hx⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
