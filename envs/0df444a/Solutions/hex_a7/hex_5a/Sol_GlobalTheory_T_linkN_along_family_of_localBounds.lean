-- Prove2me | solution 1 for GlobalTheory.T.linkN_along_family_of_localBounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:40.679748+00:00
-- url     : https://prove2.me/submissions/19940347-d3fd-4ccf-9986-e5166d4d60c8

import Mathlib
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBounds
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBoundsStatement
import Theorems.hex_74.hex_1f.Thm_GlobalTheory_LinkFam_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
theorem solution : ∀ {eps : ℝ} (Fm : FamP eps), ConclF Fm → Formalism.MainNotions.LinkN Fm := by
  first | exact @GlobalTheory.LinkFam.main | exact GlobalTheory.LinkFam.main | (intros; apply GlobalTheory.LinkFam.main <;> assumption)
