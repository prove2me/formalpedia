-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiStd.adelicAddChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:48.952706+00:00
-- url     : https://prove2.me/submissions/4cbbb8ae-5927-4d15-a574-d3661ae64660

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_81.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAdditiveCharacterEqAdelic
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiStd
namespace GlobalTheory.CompanionTheory.PsiStd
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF E) :
    adelicAddChar E a = (adelicChar E a : ℂ) := rfl
end GlobalTheory.CompanionTheory.PsiStd
