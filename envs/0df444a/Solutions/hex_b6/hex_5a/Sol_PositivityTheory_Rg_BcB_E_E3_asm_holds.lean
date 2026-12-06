-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.asm_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:07.19224+00:00
-- url     : https://prove2.me/submissions/de9889f4-90fe-4242-8238-f6357e920637

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
import Theorems.hex_08.hex_c9.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__5d4324a76311
import Theorems.hex_88.hex_7a.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f
import Theorems.hex_5c.hex_1a.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__621e1542203d
import Theorems.hex_f9.hex_f8.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__6d866fa211ee
import Theorems.hex_c3.hex_09.Thm_PositivityTheory_Rg_BcB_E_E3_asm_centIm
import Theorems.hex_2b.hex_ba.Thm_PositivityTheory_Rg_BcB_E_E3_asm_isStable_hull
import Theorems.hex_83.hex_ef.Thm_PositivityTheory_Rg_BcB_E_E3_asm_subset_hull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3.asm
theorem solution : Asm := by
  intro hFin hLocSl hLNP hCE hCR hHA hHNP hPS E _ _ _ a b D ι _ M f K₁ K₂ W₁ W₂ m₁ m₂ hK₁ hK₂ hW₁ hW₂ hcont hinv
    hwl2 htype hs₁ hs₂ haut₁ haut₂ hinf₁ hinf₂
  have fd₁ : FiniteDimensional ℂ (Submodule.span ℂ (slices₁ f)) := by
    refine hFin E a K₁ W₁ m₁ (slices₁ f) hK₁ hW₁ (fun φ hφ => ?_) hinf₁
    obtain ⟨i, y, hφ'⟩ := hφ
    obtain ⟨hl, hk⟩ := type₁ (htype i) y
    refine ⟨haut₁ φ ⟨i, y, hφ'⟩, fun u hu x => ?_, fun x => ?_⟩
    · rw [hφ']; exact hl u hu x
    · rw [hφ']; exact hk x
  have fd₂ : FiniteDimensional ℂ (Submodule.span ℂ (slices₂ f)) := by
    refine hFin E b K₂ W₂ m₂ (slices₂ f) hK₂ hW₂ (fun φ hφ => ?_) hinf₂
    obtain ⟨i, y, hφ'⟩ := hφ
    obtain ⟨hl, hk⟩ := type₂ (htype i) y
    refine ⟨haut₂ φ ⟨i, y, hφ'⟩, fun u hu x => ?_, fun x => ?_⟩
    · rw [hφ']; exact hl u hu x
    · rw [hφ']; exact hk x
  have hloc := fun i => hLocSl E a b D M (f i) (hcont i) (fun _ γ x => hinv i γ x) (fun _ => hwl2 i)
  have loc₁ : ∀ φ ∈ slices₁ f, Loc φ.1 := by
    intro φ hφ
    obtain ⟨i, y, hφ'⟩ := hφ
    rw [hφ']; exact (hloc i).1 (fd_range₂ f i hs₂ fd₂) y
  have loc₂ : ∀ φ ∈ slices₂ f, Loc φ.1 := by
    intro φ hφ
    obtain ⟨i, y, hφ'⟩ := hφ
    rw [hφ']; exact (hloc i).2 (fd_range₁ f i hs₁ fd₁) y
  have cont₁ : ∀ φ ∈ slices₁ f, Continuous φ.1 := by
    intro φ hφ
    obtain ⟨i, y, hφ'⟩ := hφ
    rw [hφ']; have := hcont i; fun_prop
  have cont₂ : ∀ φ ∈ slices₂ f, Continuous φ.1 := by
    intro φ hφ
    obtain ⟨i, y, hφ'⟩ := hφ
    rw [hφ']; have := hcont i; fun_prop
  have ha₁ := hHA E a (slices₁ f) haut₁
  have ha₂ := hHA E b (slices₂ f) haut₂
  have inf₁ : ∀ τ, HasInfCharGL (hull (slices₁ f)) τ (m₁ τ) := fun τ => ha₁.2 τ (m₁ τ) (hinf₁ τ)
  have inf₂ : ∀ τ, HasInfCharGL (hull (slices₂ f)) τ (m₂ τ) := fun τ => ha₂.2 τ (m₂ τ) (hinf₂ τ)
  refine ⟨isStable_hull _, isStable_hull _, ha₁.1, ha₂.1,
    hHNP E a (slices₁ f) fun φ hφ => ⟨haut₁ φ hφ, hLNP E a φ (haut₁ φ hφ) (loc₁ φ hφ)⟩,
    hHNP E b (slices₂ f) fun φ hφ => ⟨haut₂ φ hφ, hLNP E b φ (haut₂ φ hφ) (loc₂ φ hφ)⟩,
    centIm hCE hCR _ m₁ inf₁ cont₁ loc₁, centIm hCE hCR _ m₂ inf₂ cont₂ loc₂, inf₁, inf₂, fun i => ?_⟩
  refine hPS E a b (f i) _ _ (fun y => ?_) (fun x => ?_) (fd_range₁ f i hs₁ fd₁)
  · obtain ⟨φ, hφ⟩ := hs₁ i y
    exact ⟨φ, subset_hull _ ⟨i, y, hφ⟩, hφ⟩
  · obtain ⟨ψ, hψ⟩ := hs₂ i x
    exact ⟨ψ, subset_hull _ ⟨i, x, hψ⟩, hψ⟩
