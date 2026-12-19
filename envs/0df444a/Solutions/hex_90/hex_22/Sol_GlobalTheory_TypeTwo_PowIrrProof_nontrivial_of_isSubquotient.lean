-- Prove2me | solution 1 for GlobalTheory.TypeTwo.PowIrrProof.nontrivial_of_isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:47:06.989176+00:00
-- url     : https://prove2.me/submissions/26616567-e29d-489c-b061-057d5e0498b6

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_60.Thm_PIW_AdelClassFin_DictRing_nontrivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TypeTwo GlobalTheory.TypeTwo.PowIrrProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TypeTwo.PowIrrProof
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ G W} {ρ : Representation ℂ G V} (h : IsSubquotient σ ρ) [Nontrivial W] :
    Nontrivial V := by
  obtain ⟨S, f, hf⟩ := h
  have := hf.nontrivial
  exact Subtype.val_injective.nontrivial (α := S.toSubmodule)
end GlobalTheory.TypeTwo.PowIrrProof
