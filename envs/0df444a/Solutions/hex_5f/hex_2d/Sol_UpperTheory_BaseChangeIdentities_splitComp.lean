-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.splitComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:08:30.196967+00:00
-- url     : https://prove2.me/submissions/f19e7322-8103-405f-a14f-15e3b587dd77

import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_2d.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_SplitComp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.BaseChangeIdentities
namespace UpperTheory.BaseChangeIdentities
theorem _root_.solution (H : GlobalTheory.BcSpeh.BcSpeh) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal)
    (n : ℕ) (hn : 1 ≤ n) (π : Submodule ℂ (UA E n → ℂ)) (hπ : IsAutRepU π) :
    ∃ P : ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → SmIrr (GL (Fin n) (w.adicCompletion E)),
      ∀ w (hw : IsSplitAt w), IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) (P w hw).ρ := by
  obtain ⟨c, a, d, h, -, -, -, σ, -, -, hs⟩ := H E hE n hn π hπ
  exact ⟨fun w hw =>
    { V := _
      ρ := locProd h w (σ · w)
      smooth := GlobalTheory.SmGL.isSmooth_parInd _ _
      irred := (hs w hw).1 }, hs⟩
end UpperTheory.BaseChangeIdentities
