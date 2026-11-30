-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.relOm_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:20.594813+00:00
-- url     : https://prove2.me/submissions/7bdd7fef-eefa-4c11-8383-2df779f8f00a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_91.hex_19.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_multilinear_mem_of_span
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {K R₀ R : Type} [CommRing K] [CommRing R₀] [CommRing R] [Algebra K R₀] [Algebra K R]
    (θ : R₀ →ₐ[K] R)
    (hD : ∀ ω : Ω[R⁄K], ω ∈ Submodule.span R (Set.range fun h => KaehlerDifferential.D K R (θ h)))
    (I₀ : Ideal R₀) (J : Ideal R) (hJ : J ≤ Ideal.span (θ '' (I₀ : Set R₀))) (a : ℕ) :
    relOm K J a ≤ Submodule.span R (Set.range fun x : relOm K I₀ a => omMap θ a (x : Om K R₀ a)) := by
  set T := Submodule.span R (Set.range fun x : relOm K I₀ a => omMap θ a (x : Om K R₀ a)) with hT
  have hgen : ∀ (h₀ : R₀) (h : Fin a → R₀), (h₀ ∈ I₀ ∨ ∃ k, h k ∈ I₀) →
      form K (θ h₀) (fun k => θ (h k)) ∈ T := fun h₀ h hh =>
    Submodule.subset_span ⟨⟨form K h₀ h, Submodule.subset_span ⟨h₀, h, hh, rfl⟩⟩, omMap_form θ h₀ h⟩
  have hW : ∀ (Y : Fin a → Set R₀) (c : R),
      (∀ h : Fin a → R₀, (∀ i, h i ∈ Y i) →
        c • exteriorPower.ιMulti R a (fun i => KaehlerDifferential.D K R (θ (h i))) ∈ T) →
      ∀ v : Fin a → Ω[R⁄K], (∀ i, v i ∈ Submodule.span R ((fun y => KaehlerDifferential.D K R (θ y)) '' Y i)) →
      c • exteriorPower.ιMulti R a v ∈ T := by
    intro Y c hP v hv
    have := multilinear_mem_of_span (exteriorPower.ιMulti R a (M := Ω[R⁄K])).toMultilinearMap
      (fun i => (fun y => KaehlerDifferential.D K R (θ y)) '' Y i) (T.comap (c • LinearMap.id)) (fun w hw => by
        choose h hh hw using hw
        have e : w = fun i => KaehlerDifferential.D K R (θ (h i)) := funext fun i => (hw i).symm
        subst e
        exact hP h hh) v hv
    exact this
  have hJ1 : ∀ g₀ ∈ J, ∀ v : Fin a → Ω[R⁄K], g₀ • exteriorPower.ιMulti R a v ∈ T := by
    intro g₀ hg v
    have hg' := hJ hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine hW (fun _ => Set.univ) (θ y) (fun h _ => hgen y h (Or.inl hy)) v fun i => ?_
      rw [Set.image_univ]
      exact hD (v i)
    | zero => rw [zero_smul]; exact T.zero_mem
    | add x y _ _ hx hy => rw [add_smul]; exact T.add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_smul]; exact T.smul_mem c hx
  set W := Submodule.span R ((fun y => KaehlerDifferential.D K R (θ y)) '' (I₀ : Set R₀)) with hWdef
  have hDy : ∀ y ∈ I₀, KaehlerDifferential.D K R (θ y) ∈ W := fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩
  have hWs : ∀ y ∈ I₀, ∀ ω : Ω[R⁄K], θ y • ω ∈ W := by
    intro y hy ω
    have hω := hD ω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have e : KaehlerDifferential.D K R (θ (y * h)) =
          θ y • KaehlerDifferential.D K R (θ h) + θ h • KaehlerDifferential.D K R (θ y) := by
        rw [map_mul, Derivation.leibniz]
      have e2 : θ y • KaehlerDifferential.D K R (θ h) =
          KaehlerDifferential.D K R (θ (y * h)) - θ h • KaehlerDifferential.D K R (θ y) := by
        rw [e, add_sub_cancel_right]
      change θ y • KaehlerDifferential.D K R (θ h) ∈ W
      rw [e2]
      exact W.sub_mem (hDy _ (I₀.mul_mem_right h hy)) (W.smul_mem _ (hDy y hy))
    | zero => rw [smul_zero]; exact W.zero_mem
    | add x z _ _ hx hz => rw [smul_add]; exact W.add_mem hx hz
    | smul c x _ hx => rw [smul_comm]; exact W.smul_mem c hx
  have hJ2 : ∀ g ∈ J, KaehlerDifferential.D K R g ∈ W ∧ ∀ ω : Ω[R⁄K], g • ω ∈ W := by
    intro g hg
    have hg' := hJ hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨hDy y hy, hWs y hy⟩
    | zero => exact ⟨by rw [map_zero]; exact W.zero_mem, fun ω => by rw [zero_smul]; exact W.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add]; exact W.add_mem hx.1 hy.1, fun ω => by rw [add_smul]; exact W.add_mem (hx.2 ω) (hy.2 ω)⟩
    | smul c x _ hx =>
      refine ⟨?_, fun ω => ?_⟩
      · rw [smul_eq_mul, Derivation.leibniz]
        exact W.add_mem (W.smul_mem c hx.1) (hx.2 _)
      · rw [smul_eq_mul, mul_smul]
        exact W.smul_mem c (hx.2 ω)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g₀, g, hg, rfl⟩
  rcases hg with hg | ⟨k, hk⟩
  · exact hJ1 g₀ hg _
  · have h3 := hW (fun i => if i = k then (I₀ : Set R₀) else Set.univ) 1 (fun h hh => by
      have h4 := hgen 1 h (Or.inr ⟨k, by simpa using hh k⟩)
      rw [map_one] at h4
      exact h4) (fun i => KaehlerDifferential.D K R (g i)) (fun i => by
      by_cases hi : i = k
      · subst hi
        simpa using (hJ2 _ hk).1
      · simp only [if_neg hi, Set.image_univ]
        exact hD _)
    rw [one_smul] at h3
    exact T.smul_mem g₀ h3
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
