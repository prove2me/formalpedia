-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.cmMir
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:49.86998+00:00
-- url     : https://prove2.me/submissions/0bbd7be2-6c5d-4f18-b4d0-b05674df6d18

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_7b.hex_fb.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_map
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_tInv
import Theorems.hex_4d.hex_ce.Thm_GlobalTheory_CompanionTheory_CMMirror_mirData_map
import Theorems.hex_10.hex_a9.Thm_GlobalTheory_CompanionTheory_CMMirror_mirData_tInv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution : Dict → CMGood → GrpTop → BdetLaw → ExtLaw → ParLaw → MirGen → CMMir := by
  intro hD hCM hT hB hE hP hM F E _ _ _ _ _ σ χ c h1 h2 h3 h4 ι _ _ i₀ i₁ two
  have hG := hCM F E σ χ c h1 h2 h3 h4
  obtain ⟨hc, -, hi, -, -⟩ := hD F E
  obtain ⟨t2, lc, sc, -⟩ := hT E (AE F E) (adCM σ χ) hG ι 1
  have hK := hG.toGoodL.kcpt ι
  have hm := mirData_map hc hi σ χ hG hB hE hP two i₀ i₁
  have ht := mirData_tInv hc hi σ χ hG hB hE hP two i₀ i₁
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ _ ρ hρ
    have h := ((hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₀ i₁ 1 1 1 _ _ _ sc hm).2 rfl rfl).1
    rwa [comap_map, comap_map] at h
  · intro W _ _ _ ρ hρ
    have h := (hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₁ i₀ 1 1 1 _ _ _ sc ht).1
    rw [comap_tInv, comap_tInv, compl_compl] at h
    convert h using 2
    ring
  · intro W _ _ _ ρ hρ
    have h := ((hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₀ i₁ 1 1 1 _ _ _ sc hm).2 rfl rfl).2
    rwa [comap_map, comap_map] at h
