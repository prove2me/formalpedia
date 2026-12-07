-- Prove2me | solution 1 for GlobalTheory.AutMult.MultAssembly.toHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:38.181215+00:00
-- url     : https://prove2.me/submissions/3c9a0c25-4803-44f3-88e8-69a8f59a4cfd

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_ba.hex_97.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RadfordShufflePolynomialHolds
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIntertwiner
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAllMaps
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalMultiplicityEqDiscreteSeriesModelMaps
import Theorems.hex_a0.hex_45.Thm_GlobalTheory_AutMult_MultAssembly_continuous_of_mem_allMaps
import Theorems.hex_7a.hex_4b.Thm_GlobalTheory_AutMult_MultAssembly_eq_of_represents_cont
import Theorems.hex_73.hex_35.Thm_GlobalTheory_AutMult_MultAssembly_represents_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.MultAssembly
open GlobalTheory.CuspMult
variable {D : D7} {θ : D.what₂.Tau → (TensorProduct D.host.F (Ainf D.host.F) D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
variable (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable {μ}
variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GfC V) W}
namespace GlobalTheory.AutMult.MultAssembly
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (hθ : IsInfFam θ) :
    Function.Injective (toHom (σ := σ) (M := M) μ hP hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (LinearMap.ext fun w => ?_)
  have h0 : phiOf μ (f.1 w) = 0 := congrArg (fun Ψ : homFinDS σ M (RG V μ) (GlobalTheory.Cusp.L2cusp V μ) => Ψ.1 w) hf
  have hr := (phiOf_spec (μ := μ) hP hθ (f.2.1 w)).2
  rw [h0] at hr
  exact eq_of_represents_cont (continuous_of_mem_allMaps (f.2.1 w)) (fun _ => continuous_const) hr represents_zero
end GlobalTheory.AutMult.MultAssembly
