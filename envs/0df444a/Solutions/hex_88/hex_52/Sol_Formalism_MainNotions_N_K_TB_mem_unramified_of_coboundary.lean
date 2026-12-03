-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TB.mem_unramified_of_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:44:21.162046+00:00
-- url     : https://prove2.me/submissions/e119a570-cc1c-472c-aacc-fb221e3c0571

import Definitions.hex_a9.hex_e4.Def_Formalism_AdmissibleDesigns_TrCMemZ1D
import Definitions.hex_2d.hex_db.Def_Formalism_AdmissibleDesigns_MemUnramifiedOfCoboundary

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
variable {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M] (ρ : Representation O Γ M)
namespace Formalism.MainNotions.N.K.TB
theorem _root_.solution (I : Subgroup Γ) (z : coZ1s ρ) (m : M) (hm : ∀ g ∈ I, (z : Γ → M) g = ρ g m - m) :
    (Submodule.mkQ _ z : H1z ρ) ∈ unrH1 ρ I := by
  rw [unrH1, LinearMap.mem_ker, Formalism.NG.resH1, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨m, ?_⟩
  funext g
  exact (hm g.1 g.2).symm
end Formalism.MainNotions.N.K.TB
