-- Prove2me | solution 2 for GlobalTheory.LinkFam.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:40.26377+00:00
-- url     : https://prove2.me/submissions/298d603f-3a0c-45c5-a7c8-179e15e7a66a

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Definitions.hex_57.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusionStatement
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBounds
import Theorems.hex_e8.hex_3b.Thm_Formalism_MainNotions_N_linkN_of
import Theorems.hex_ca.hex_0b.Thm_Formalism_MainNotions_TwistedPlaces_stmtF_holds
import Theorems.hex_f4.hex_54.Thm_GlobalTheory_T_admittedStatements_of_localBoundsConclusion_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.LinkFam
namespace GlobalTheory.LinkFam
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), ConclF Fm → Formalism.MainNotions.LinkN Fm := by
  intro eps Fm hC
  obtain ⟨C, x0, h⟩ := hC
  have hA : Formalism.MainNotions.TwistedPlaces.AdmF Fm := ⟨C, x0, fun x hx hx1 i hS => by
    obtain ⟨X, hX⟩ := h x hx hx1 i hS
    exact GlobalTheory.T.admittedStatements_of_localBoundsConclusion_alt _ _ _ X C hX⟩
  exact Formalism.MainNotions.N.linkN_of Fm hA (Formalism.MainNotions.TwistedPlaces.stmtF_holds Fm)
end GlobalTheory.LinkFam
