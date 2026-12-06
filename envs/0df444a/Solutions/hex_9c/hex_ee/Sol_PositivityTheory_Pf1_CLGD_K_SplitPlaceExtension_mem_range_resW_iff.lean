-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.mem_range_resW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:49.806177+00:00
-- url     : https://prove2.me/submissions/4e79f757-910a-4c6e-9068-e2a64bfd870a

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_a8.hex_b9.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_mem_Weil_of_resG
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
variable {E M Ω : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Field Ω]
  [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 M)}
namespace PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
theorem _root_.solution (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (σ : Weil h) :
    σ ∈ (resW h h').range ↔ (σ : G E Ω) ∈ (resG E (E' := M) (Ω := Ω)).range := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : G M Ω), rfl⟩
  · rintro ⟨τ, hτ⟩
    have hm : τ ∈ Weil h' := mem_Weil_of_resG h h' τ (hτ ▸ σ.2)
    exact ⟨⟨τ, hm⟩, Subtype.ext hτ⟩
end PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
