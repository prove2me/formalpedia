-- Prove2me | solution 1 for GlobalTheory.T.hostField_image_mem_unramified_adjoin_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:37:40.681138+00:00
-- url     : https://prove2.me/submissions/a6d91ec3-61e8-435c-818e-85c24c079fc3

import Mathlib
import Definitions.hex_f9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostFieldImageMemUnramifiedAdjoinRootsOfUnity
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_fb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostFieldImageMemUnramifiedAdjoinRootsOfUnityStatement
import Theorems.hex_51.hex_5e.Thm_GlobalTheory_HostImage_host_image_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (x : D.host.E), (D.nbr i w hw).j (algebraMap D.host.E D.nd.Om x) ∈ MaximalUnramifiedExtension (D.nd.l i) ⊔ IntermediateField.adjoin ℚ_[D.nd.l i] {y : Om (D.nd.l i) | y ^ (D.nd.l i ^ D.nd.s0 i) = 1} := by
  first | exact @GlobalTheory.HostImage.host_image_mem | exact GlobalTheory.HostImage.host_image_mem | (intros; apply GlobalTheory.HostImage.host_image_mem <;> assumption)
