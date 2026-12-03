-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coc_zero_of_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:44:58.340152+00:00
-- url     : https://prove2.me/submissions/1406529f-9abc-4fe4-8269-7b55a54c71bc

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr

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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (c : coZ1s ρ) (J : Subgroup G) (hJ : ∀ g ∈ J, ∀ m, ρ g m = m)
    (h : resH1 ρ J (Submodule.Quotient.mk c) = 0) : ∀ g ∈ J, (c : G → M) g = 0 := by
  intro g hg
  have h' : restrictCocycles1 ρ J c ∈ (coB1 (resRep ρ J)).comap (coZ1s (resRep ρ J)).subtype :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨m, hm⟩ := h'
  have h2 : ρ g m - m = (c : G → M) g := congrFun hm ⟨g, hg⟩
  rw [← h2, hJ g hg, sub_self]
end Formalism.MainNotions.N.K.ShaT
