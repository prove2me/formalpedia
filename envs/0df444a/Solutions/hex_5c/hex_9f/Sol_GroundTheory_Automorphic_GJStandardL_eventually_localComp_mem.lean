-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.eventually_localComp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:57.857131+00:00
-- url     : https://prove2.me/submissions/c868d4ca-13a6-4815-9863-70e0ffec161f

import Mathlib
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
import Definitions.hex_cc.hex_d3.Def_GroundTheory_AutomorphicForms_GL2_GJFELevi
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Theorems.hex_6d.hex_31.Thm_GroundTheory_Automorphic_AdelicGLn_eventually_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) :
    ∀ᶠ v in cofinite, localComp n v g ∈ integralGL (v.adicCompletion K) n :=
  AdelicGLn.eventually_mem_integralGL K n g
end GroundTheory.Automorphic.GJStandardL
