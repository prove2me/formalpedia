-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TempRes.tempered_resRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:05.560905+00:00
-- url     : https://prove2.me/submissions/97232169-6f50-47a5-8505-bb328fe32c95

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_52.hex_21.Thm_GlobalTheory_CompanionTheory_TempRes_isPurePair_iff
import Theorems.hex_9f.hex_ea.Thm_GlobalTheory_CompanionTheory_TempRes_resF_ne_zero
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w')
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.CompanionTheory.TempRes
theorem _root_.solution (a : WDRep h V) : (resRep h h' a).Tempered ↔ a.Tempered := by
  have hq : ((normV w' : ℕ) : ℝ) = ((normV w : ℕ) : ℝ) ^ resF h h' := by
    rw [normV_eq_pow_resF h h']; push_cast; rfl
  have hd : deg (resW h h' (frob h')) = (resF h h' : ℕ) := by
    rw [deg_resW, deg_frob, mul_one]
  constructor
  · intro ht φ hφ
    have h1 := ht (frob h') deg_frob
    rw [hq] at h1
    exact (isPurePair_iff a (resF_ne_zero h h') hφ hd).mp h1
  · intro ht φ' hφ'
    rw [hq]
    have hd' : deg (resW h h' φ') = (resF h h' : ℕ) := by rw [deg_resW, hφ', mul_one]
    exact (isPurePair_iff a (resF_ne_zero h h') deg_frob hd').mpr (ht _ deg_frob)
end GlobalTheory.CompanionTheory.TempRes
