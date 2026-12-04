-- Prove2me | solution 1 for GlobalTheory.T.localisationPointEigenSystem_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:31.469625+00:00
-- url     : https://prove2.me/submissions/a7ae4087-2606-4615-bf54-9431f2c4c3ae

import Mathlib
import Definitions.hex_75.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationPointEigenSystemMem
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationPointEigenSystemMemStatement
import Theorems.hex_47.hex_fa.Thm_GlobalTheory_PointEigen_ptSys_mem_eigSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (M : MtFam D), AVTied D M → ∀ (i : D.nd.Loc) (x : D.nd.X i), ptSys D i x ∈ EigSet (M.loc i) (D.nd.l i) (D.nd.Q i) := by
  first | exact @GlobalTheory.PointEigen.ptSys_mem_eigSet | exact GlobalTheory.PointEigen.ptSys_mem_eigSet | (intros; apply GlobalTheory.PointEigen.ptSys_mem_eigSet <;> assumption)
end _root_.GlobalTheory.T
