-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.frac_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:47.719918+00:00
-- url     : https://prove2.me/submissions/7744a143-0f73-484f-924c-abfc73b96eeb

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution {ℓ : ℕ} (hO : PadicCoeff ℓ O) (hF : FracTop O) {ϖ : O} (hϖ : Irreducible ϖ)
    {U : Set (FractionRing O)} (hU : U ∈ nhds (0 : FractionRing O)) :
    ∃ k : ℕ, algebraMap O (FractionRing O) '' ((Ideal.span {ϖ ^ k} : Ideal O) : Set O) ⊆ U := by
  haveI := hO.ring
  have hpre : algebraMap O (FractionRing O) ⁻¹' U ∈ nhds (0 : O) :=
    hF.emb.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨k, hk⟩ := (isAdic_iff.1 hO.adic).2 _ hpre
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  refine ⟨k, ?_⟩
  rw [Set.image_subset_iff, ← Ideal.span_singleton_pow, ← hm]
  exact hk
end Formalism.MainNotions.N.KLat
