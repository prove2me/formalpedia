-- Prove2me | solution 1 for GlobalTheory.PendOf.EigSpanProof.Phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:12.726345+00:00
-- url     : https://prove2.me/submissions/8acf1ebe-2ba0-44cc-8f5c-413e31e83110

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
import Theorems.hex_5f.hex_f9.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_EigSpan_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.EigSpanProof
variable {D : D7}
namespace GlobalTheory.PendOf.EigSpanProof
theorem _root_.solution {i : D.nd.Loc} (s : Sec D i) (w : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) :
    s.Φ w ∈ ptPart D i := by
  have hw : w ∈ ⨆ x, heckeEig (D.nd.T i) (D.nd.act i) x := by
    rw [Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.EigSpan_holds D.nd i]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun w => s.Φ w ∈ ptPart D i) hw
    (fun x v hv => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun v v' h h' => by rw [map_add]; exact Submodule.add_mem _ h h')
  exact Submodule.mem_iSup_of_mem (some x)
    (Submodule.mem_iSup_of_mem (Option.some_ne_none x) (s.eig x v hv))
end GlobalTheory.PendOf.EigSpanProof
