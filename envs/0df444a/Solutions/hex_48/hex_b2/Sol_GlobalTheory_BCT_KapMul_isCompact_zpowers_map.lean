-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.isCompact_zpowers_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:45.944113+00:00
-- url     : https://prove2.me/submissions/d87e51eb-12fa-43cb-ad58-5506490b16a6

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology
variable {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [TopologicalSpace G]
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution [T2Space G] (f : G₁ →* G) (hf : Continuous f) {x : G₁}
    (h : IsCompact (closure (Subgroup.zpowers x : Set G₁))) : IsCompact (closure (Subgroup.zpowers (f x) : Set G)) := by
  refine (h.image hf).of_isClosed_subset isClosed_closure (closure_minimal ?_ (h.image hf).isClosed)
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact Set.image_mono subset_closure
end GlobalTheory.BCT.KapMul
