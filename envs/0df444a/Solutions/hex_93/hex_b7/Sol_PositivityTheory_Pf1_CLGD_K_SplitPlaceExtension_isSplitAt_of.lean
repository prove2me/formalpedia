-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.isSplitAt_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:27.477585+00:00
-- url     : https://prove2.me/submissions/0b86dbd2-0e74-4685-918e-756dcf946e74

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_bf.hex_a4.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_conj_algebraMap
import Theorems.hex_f3.hex_64.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_le_of_under_le
import Theorems.hex_55.hex_1d.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_mem_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {E M Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field M] [NumberField M] [IsCMField M] [Field Ω]
  [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 M)}
theorem solution (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (hs : IsSplitAt w) : IsSplitAt w' := by
  obtain ⟨u, hne, hu⟩ := hs
  have hcE : ∀ x : 𝓞 E, algebraMap (𝓞 E) (𝓞 M) (IsCMField.ringOfIntegersComplexConj E x) =
      IsCMField.ringOfIntegersComplexConj M (algebraMap (𝓞 E) (𝓞 M) x) := fun x => by
    apply RingOfIntegers.ext
    exact (conj_algebraMap (x : E)).symm
  haveI := w'.isPrime
  refine ⟨⟨Ideal.comap (IsCMField.ringOfIntegersComplexConj M) w'.asIdeal, Ideal.comap_isPrime _ _, ?_⟩, ?_, ?_⟩
  · intro h0
    apply w'.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hx' : (IsCMField.ringOfIntegersComplexConj M).symm x ∈
        Ideal.comap (IsCMField.ringOfIntegersComplexConj M) w'.asIdeal := by
      rw [Ideal.mem_comap, AlgEquiv.apply_symm_apply]
      exact hx
    rw [h0, Ideal.mem_bot] at hx'
    rw [Ideal.mem_bot]
    simpa using congrArg (IsCMField.ringOfIntegersComplexConj M) hx'
  · intro heq
    have hst : ∀ x : 𝓞 M, IsCMField.ringOfIntegersComplexConj M x ∈ w'.asIdeal → x ∈ w'.asIdeal := by
      intro x hx
      have hx' : x ∈ Ideal.comap (IsCMField.ringOfIntegersComplexConj M) w'.asIdeal := Ideal.mem_comap.2 hx
      have e := congrArg HeightOneSpectrum.asIdeal heq
      simp only at e
      rwa [e] at hx'
    have hwst : ∀ x : 𝓞 E, IsCMField.ringOfIntegersComplexConj E x ∈ w.asIdeal → x ∈ w.asIdeal := by
      intro x hx
      rw [mem_iff h h'] at hx ⊢
      rw [hcE] at hx
      exact hst _ hx
    haveI := w.isPrime
    have hle : u.asIdeal ≤ w.asIdeal :=
      le_of_under_le w.asIdeal hwst u.asIdeal (congrArg HeightOneSpectrum.asIdeal hu).le
    exact hne (HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top hle))
  · apply HeightOneSpectrum.ext
    ext x
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap]
    rw [AlgEquiv.commutes]
