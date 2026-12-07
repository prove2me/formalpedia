-- Prove2me | solution 1 for GlobalTheory.UnramifiedHomBound.length_unrHom_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:27:13.749524+00:00
-- url     : https://prove2.me/submissions/de989978-fd69-4920-8171-3599b0098692

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRecStatement
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
import Theorems.hex_10.hex_24.Thm_GlobalTheory_UnramifiedHomBound_homToH1_injective
import Theorems.hex_48.hex_6b.Thm_GlobalTheory_UnramifiedHomBound_homToH1_mem_unrH1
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
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.UnramifiedHomBound
namespace GlobalTheory.UnramifiedHomBound
theorem _root_.solution (h : ReciprocityTheory.ChartRestriction.T2.VhE) (D : D7) (i : D.nd.Loc) :
    Module.length (D.nd.O i) ↥(TruncatedSeriesCountingIdentities.unrHom i) ≤
      Module.length (D.nd.O i) (D.nd.O i ⧸ Ideal.span {((D.nd.l i : ℕ) : D.nd.O i)}) *
        (padicValNat (D.nd.l i) (classNumber D.host.E) : ℕ∞) := by
  have hcm : IsCMField D.host.E := D.host.isCMField_hostE
  have hU : ∀ c ∈ TruncatedSeriesCountingIdentities.unrHom i, ∀ g h, c (g * h) = c g + c h := fun c hc => hc.2.1
  rw [(LinearEquiv.ofInjective _ (homToH1_injective _ hU)).length_eq]
  refine h D.host.E D.nd.Om D.nd.plOm.1 D.nd.plOm.2 (D.nd.l i) (D.nd.O i)
    (Or.inr (IsTotallyComplex.nrRealPlaces_eq_zero _)) (KmodO (D.nd.O i))
    ⟨Submodule.quotEquivOfEq _ _ (Submodule.one_eq_range).symm⟩ _ (fun _ _ => rfl) _ ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, rfl, c.2.1⟩
  · rintro v _ ⟨c, rfl⟩
    exact homToH1_mem_unrH1 _ hU _ c (c.2.2.2 v)
end GlobalTheory.UnramifiedHomBound
