-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.lemmaPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:18:17.486567+00:00
-- url     : https://prove2.me/submissions/50bacc7f-f521-457d-88eb-aa7d1f82dbc8

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_0e.hex_e7.Thm_GlobalTheory_PsiShiftProof_exists_psi
import Theorems.hex_29.hex_31.Thm_GlobalTheory_PsiShiftProof_psiRing
import Theorems.hex_79.hex_1e.Thm_GlobalTheory_PsiShiftProof_coord_maps
import Theorems.hex_90.hex_21.Thm_GlobalTheory_PsiShiftProof_coord_surj
import Theorems.hex_be.hex_32.Thm_GlobalTheory_PsiShiftProof_exists_pull_basis
import Theorems.hex_29.hex_7d.Thm_GlobalTheory_PsiShiftProof_exists_Psi__297d90
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_PsiShiftProof_mem_sh_span
import Theorems.hex_a7.hex_71.Thm_GlobalTheory_PsiShiftProof_exists_lat_basis
import Theorems.hex_ae.hex_a1.Thm_GlobalTheory_PsiShiftProof_pull_span
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_PsiLemmaCompare_assemble_bijective
import Theorems.hex_a7.hex_f9.Thm_GlobalTheory_PsiLemmaCompare_psiMod_iff
import Theorems.hex_56.hex_7a.Thm_GlobalTheory_PsiLemmaCompare_psiRing_iff
import Theorems.hex_69.hex_b2.Thm_GlobalTheory_PsiShiftProof_psi_assemble


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.LemmaPsi := by
  intro l hl k _ _ h5 R ι hι
  obtain ⟨ψ, hψ⟩ := exists_psi hι
  have hR := psiRing hι hψ
  refine ⟨assemble_bijective k l, ψ, fun x y h => by rw [hψ, h, psi_assemble], hR, ?_⟩
  intro V _ _ _ _ _ _ _ _ f g₀ g hf ht hg₀ hg hc
  obtain ⟨Ψ, hΨ⟩ := exists_Psi hf ht ψ hR.1
  have hcomm : ∀ x, Ψ (g x) = g₀ (Ψ x) := by
    intro x
    obtain ⟨c, hc'⟩ := exists_pull_basis hf ht (Module.finBasis k⸨X⸩ V)
    rw [← c.sum_repr x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc', hg, ← hc, hΨ, hΨ, hg₀, hR.2.2.1]
  refine ⟨Ψ, (psiMod_iff R ψ ((psiRing_iff R ψ).1 hR) f g₀ g Ψ).2 ⟨hΨ, hcomm, ?_⟩⟩
  intro M hM hC a h1 h2
  obtain ⟨n, b, rfl⟩ := exists_lat_basis hM
  obtain ⟨c, hcb⟩ := exists_pull_basis hf ht b
  rw [pull_span R.φ_int hf b c hcb]
  let G : Matrix (Fin n) (Fin n) k⸨X⸩ := Matrix.of fun i m => b.repr (g₀ (b m)) i
  have hG : ∀ i m, (G - 1) i m ∈ Dp k 1 := by
    intro i m
    have := (mem_sh_span b 1 _).1 (hC (b m) (Submodule.subset_span ⟨m, rfl⟩)) i
    simpa [G, Matrix.one_apply, Finsupp.single_apply, eq_comm] using this
  have hker : ∀ x, Ψ x = 0 ↔ ∀ i, ψ (c.repr x i) = 0 := by
    intro x
    have : Ψ x = ∑ i, ψ (c.repr x i) • b i := by
      conv_lhs => rw [← c.sum_repr x, map_sum]
      simp only [hcb, hΨ]
    rw [this]
    exact ⟨Fintype.linearIndependent_iff.1 b.linearIndependent _, fun h => by simp [h]⟩
  have hop : ∀ x i, c.repr (g x - x) i = ∑ m, R.φ (G i m) * R.γ (c.repr x m) - c.repr x i := by
    intro x i
    have h3 : ∀ m, c.repr (g (c m)) i = R.φ (G i m) := by
      intro m
      rw [hcb, ← hc, ← b.sum_repr (g₀ (b m)), map_sum]
      simp only [hf _, ← hcb]
      rw [c.repr_sum_self]
      rfl
    rw [map_sub, Finsupp.sub_apply]
    congr 1
    conv_lhs => rw [← c.sum_repr x, map_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hg, map_smul, Finsupp.smul_apply, h3, smul_eq_mul, mul_comm]
  ext z
  simp only [FrobeniusBinomialReduction.kerPsi, Set.mem_image, Set.mem_setOf_eq, mem_sh_span]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun i => ?_, by rw [map_sub, hcomm, hx2, map_zero, sub_zero]⟩
    rw [hop]
    exact coord_maps hι hψ h5 G hG h1 h2 _ ((hker x).1 hx2) hx1 i
  · rintro ⟨hz1, hz2⟩
    obtain ⟨x, x1, x2, x3⟩ := coord_surj hι hψ h5 G hG h1 h2 _ ((hker z).1 hz2) hz1
    refine ⟨∑ i, x i • c i, ⟨by simpa only [c.repr_sum_self] using x2,
      (hker _).2 (by simpa only [c.repr_sum_self] using x1)⟩, c.ext_elem fun i => ?_⟩
    rw [hop, c.repr_sum_self, x3]
end GlobalTheory.PsiShiftProof
