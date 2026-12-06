-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.mirData_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:05.436944+00:00
-- url     : https://prove2.me/submissions/14adb3af-26d6-447f-bf17-17c2017c6f43

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_stab
import Theorems.hex_e6.hex_5d.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_kGL
import Theorems.hex_c3.hex_dd.Thm_GlobalTheory_CompanionTheory_CMMirror_map_i
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_bdet
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_det
import Theorems.hex_7b.hex_fb.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_map
import Theorems.hex_c9.hex_1d.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_mp
import Theorems.hex_c5.hex_79.Thm_GlobalTheory_CompanionTheory_CMMirror_one_toIdele
import Theorems.hex_9b.hex_d7.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_sub
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val
import Theorems.hex_df.hex_31.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_univ
import Theorems.hex_e7.hex_d8.Thm_GlobalTheory_CompanionTheory_CMMirror_ht_mirror
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_CompanionTheory_CMMirror_diag_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ThK_Dbl_IsEmb_par


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (hc : Continuous (eqv F E))
    (hi : ∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) (σ : E →ₐ[F] E) (χ : Chr F E)
    (hG : (adCM σ χ).Good) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) [T2Space (GL ι (AE F E))]
    (two : 2 ≤ Fintype.card ι) (i₀ i₁ : ι) :
    MirData (mpp F E ι) ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) i₀ i₁ 1 1 1 ((adCM σ χ).htGL {i₀})
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) ((adCM σ χ).htGL Set.univ) := by
  have hP0 := fun s : Set ι => (hP E (AE F E) (adCM σ χ) hG ι 1 s).1
  have hL := hG.toGoodL
  have htop : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) ⊤ ((adCM σ χ).htGL Set.univ) := by
    have h := hP0 Set.univ
    rw [h.2.2.2.2] at h
    exact h.2.2.2.1
  refine
    { two := two
      sq := mul_one 1
      cont := cont_mp hc
      cpt := hL.kcpt ι
      piK := fun κ hκ => ⟨mpp F E ι κ, map_mem_kGL σ χ κ hκ, by rw [diag_one, mul_one, one_mul]⟩
      piΓ := ?_
      trans := ?_
      par := by rw [comap_map]; exact (hP0 _).1
      par' := by rw [comap_map]; exact (hP0 _).1
      ht := by rw [comap_map]; exact (hP0 _).2.2.2.1
      ht' := by rw [comap_map]; exact isHt_sub (hP0 _).2.2.2.1 htop
      htl := htop
      val := fun p hp => ⟨(one_toIdele _).symm, by
        rw [htGL_val _ hL hB hE _ p ((map_mem_stab _ p _).1 hp), lg_bdet σ χ]⟩
      val' := fun p hp => ⟨(one_toIdele _).symm,
        (ht_mirror _ hL hB hE i₁ p ((map_mem_stab _ p _).1 hp)).trans (by rw [lg_bdet σ χ])⟩
      vall := fun g => by rw [htGL_univ _ hL hB hE, lg_det σ χ] }
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (map_i σ χ hi x).symm⟩
  · rintro s - g ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [map_i σ χ hi, mul_inv_cancel]
    exact one_mem _
end GlobalTheory.CompanionTheory.CMMirror
