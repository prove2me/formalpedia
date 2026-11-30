-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.isCyclotomic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:57.920802+00:00
-- url     : https://prove2.me/submissions/31b92ef0-9990-42cd-9d74-1887f1d39fe3

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_PsiLemmaCompare_vv_eq
import Theorems.hex_e3.hex_51.Thm_GlobalTheory_PsiLemmaCompare_vv_ne
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_PsiLemmaCompare_single_eq
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_PsiLemmaCompare_substL_eq
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_PsiLemmaCompare_exists_mul_pow
import Theorems.hex_8d.hex_fb.Thm_GlobalTheory_PsiLemmaCompare_phiPi_eq
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_PsiLemmaCompare_gam_const
import Theorems.hex_1b.hex_74.Thm_GlobalTheory_PsiLemmaCompare_gam_ne
import Theorems.hex_27.hex_45.Thm_GlobalTheory_PsiLemmaCompare_gam_coe
import Theorems.hex_51.hex_bd.Thm_GlobalTheory_PsiLemmaCompare_deltaInv_coe
import Theorems.hex_fb.hex_48.Thm_GlobalTheory_PsiLemmaCompare_deltaInv_mul
import Theorems.hex_df.hex_89.Thm_GlobalTheory_PsiLemmaCompare_deltaInv_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) :
    OnePlusPowerCharacters.IsCyclotomic R ι ↔ FrobeniusBinomialReduction.IsCyclotomic R ι := by
  constructor
  · rintro ⟨⟨u, hu⟩, hint, hinv, hφ, hγ⟩
    have hA : ∀ a : k⟦X⟧, FrobeniusBinomialReduction.DeltaInv k l (ι (a : k⸨X⸩)) := by
      intro a
      obtain ⟨b, hb⟩ := hint a
      rw [hb, deltaInv_coe, hinv]
      exact ⟨a, hb⟩
    have hv : FrobeniusBinomialReduction.DeltaInv k l (ι (vv k)) := by rw [vv_eq]; exact hA _
    refine ⟨?_, ?_, ⟨u, hu⟩, fun x => by rw [hφ, phiPi_eq], ?_⟩
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        rw [← LaurentSeries.single_order_mul_powerSeriesPart x, single_eq, map_mul, map_zpow₀]
        exact deltaInv_mul (deltaInv_zpow hv _) (hA _)
      · intro hy
        obtain ⟨n, c, hc⟩ := exists_mul_pow y
        obtain ⟨e, he⟩ : ∃ e, l - 1 = e + 1 := ⟨l - 2, by have := hl.out.two_le; omega⟩
        have hb : y * ι (vv k) ^ n = ((c * ((u : k⟦X⟧) * PowerSeries.X ^ e) ^ n : k⟦X⟧) : k⸨X⸩) := by
          rw [hu, he, map_mul, map_pow, map_mul, map_pow, ← hc, ← vv_eq]
          ring
        have h2 : FrobeniusBinomialReduction.DeltaInv k l (y * ι (vv k) ^ n) :=
          deltaInv_mul hy (by simpa using deltaInv_zpow hv n)
        rw [hb, deltaInv_coe, hinv] at h2
        obtain ⟨a, ha⟩ := h2
        have hne : ι (vv k) ≠ 0 := (map_ne_zero ι).2 vv_ne
        refine ⟨(a : k⸨X⸩) / vv k ^ n, ?_⟩
        rw [map_div₀, map_pow, ha, ← hb, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
    · ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨hint a, hA a⟩
      · rintro ⟨⟨b, rfl⟩, hb⟩
        rw [deltaInv_coe, hinv] at hb
        exact hb
    · have : (ι : k⸨X⸩ →+* k⸨X⸩).comp (R.γ : k⸨X⸩ →+* k⸨X⸩) =
          (substHom _ (gam_const (k := k) (l := l)) gam_ne).comp (ι : k⸨X⸩ →+* k⸨X⸩) := by
        refine hom_ext fun a => ?_
        obtain ⟨b, hb⟩ := hint a
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [hγ a b hb, hb, substHom_coe, OnePlusPowerCharacters.gammaPi]
      intro x
      rw [FrobeniusBinomialReduction.gamπ, substL_eq _ gam_const gam_ne]
      simpa only [RingHom.comp_apply, RingHom.coe_coe] using RingHom.congr_fun this x
  · rintro ⟨-, hA, hu, hφ, hγ⟩
    refine ⟨hu, fun a => ?_, fun b => ?_, fun x => by rw [hφ, phiPi_eq], fun a b hab => ?_⟩
    · have : ι (a : k⸨X⸩) ∈ Set.range (fun a : k⟦X⟧ => ι (a : k⸨X⸩)) := ⟨a, rfl⟩
      rw [hA] at this
      exact this.1
    · rw [← deltaInv_coe]
      change _ ↔ (b : k⸨X⸩) ∈ Set.range (fun a : k⟦X⟧ => ι (a : k⸨X⸩))
      rw [hA]
      exact ⟨fun h => ⟨⟨b, rfl⟩, h⟩, fun h => h.2⟩
    · rw [hγ, hab, gam_coe]
end GlobalTheory.PsiLemmaCompare
