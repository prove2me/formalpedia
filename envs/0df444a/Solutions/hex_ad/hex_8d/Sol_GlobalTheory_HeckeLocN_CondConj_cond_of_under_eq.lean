-- Prove2me | solution 1 for GlobalTheory.HeckeLocN.CondConj.cond_of_under_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:18.863537+00:00
-- url     : https://prove2.me/submissions/b87dcda7-83ca-404a-a35b-99e1c5885c93

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOne
import Definitions.hex_7e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPowUnitsOfUnderEq
import Definitions.hex_48.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsOverRealPlacesAndConjStable
import Theorems.hex_6f.hex_de.Thm_GlobalTheory_HeckeLocN_CondConj_unrAt_of_under_eq
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open GlobalTheory GlobalTheory.HeckeLocN GlobalTheory.HeckeLocN.CondConj
namespace GlobalTheory.HeckeLocN.CondConj
theorem _root_.solution {R : Ranks} (H : Host R) {l : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 H.E))} {χ : HChar H.E}
    (h : IsPsi l Q χ) {v v' : HeightOneSpectrum (𝓞 H.E)} (hv : v.under (𝓞 H.F) = v'.under (𝓞 H.F)) (hQ : v ∈ Q) : v' ∈ Q := by
  letI := H.cmStar
  haveI : IsCMField H.E := H.isCMField_hostE
  by_contra hn
  refine (h.ram v).1 (unrAt_of_under_eq (F := H.F) (fun x => ?_) ?_ ?_ h.triv h.tame hv ((h.ram v').2 hn)) hQ
  · exact IsCMField.complexConj_apply_eq_self H.E x
  · exact Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H.E) H.E
  · by_contra hh
    push Not at hh
    exact IsCMField.complexConj_ne_one H.E (AlgEquiv.ext hh)
end GlobalTheory.HeckeLocN.CondConj
