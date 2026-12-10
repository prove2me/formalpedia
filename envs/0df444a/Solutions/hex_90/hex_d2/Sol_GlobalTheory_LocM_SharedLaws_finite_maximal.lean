-- Prove2me | solution 1 for GlobalTheory.LocM.SharedLaws.finite_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:33.949112+00:00
-- url     : https://prove2.me/submissions/ea2a0b7c-6613-44ec-ace5-bc07ce5462c3

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_b3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExistsStatement
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Theorems.hex_dc.hex_a6.Thm_GlobalTheory_LocM_SharedLaws_exists_finite_generic
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open TopologicalSpace
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.SharedLaws
variable {X : Type} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
namespace GlobalTheory.LocM.SharedLaws
theorem _root_.solution {F : Set X} (hF : IsClosed F) :
    Finite {x : X // x ∈ F ∧ ∀ x' : X, x' ∈ F → x' ⤳ x → x' = x} := by
  obtain ⟨G, hG, hGF, h⟩ := exists_finite_generic hF
  refine (hG.subset (s := G) (t := {x | x ∈ F ∧ ∀ x' : X, x' ∈ F → x' ⤳ x → x' = x}) ?_).to_subtype
  rintro x ⟨hx, hm⟩
  obtain ⟨g, hg, hgx⟩ := h x hx
  exact hm g (hGF hg) hgx ▸ hg
end GlobalTheory.LocM.SharedLaws
