-- Prove2me | solution 1 for GlobalTheory.FitHecke.hypOutside_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:36:51.891472+00:00
-- url     : https://prove2.me/submissions/0a7680d7-1100-4e19-8831-05f09f8df12a

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (J : Subgroup (GAf D.host.E D.R.nV)) (χ : J →* ℂˣ)
    {B B' : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))} (hB : B ⊆ B') (h : NG.HypOutside J χ B) :
    NG.HypOutside J χ B' := by
  intro κ hκ
  apply h κ
  intro v hv
  apply hκ v
  rw [Set.mem_compl_iff, not_not]
  rw [Set.mem_compl_iff, not_not] at hv
  exact hB hv
end GlobalTheory.FitHecke
