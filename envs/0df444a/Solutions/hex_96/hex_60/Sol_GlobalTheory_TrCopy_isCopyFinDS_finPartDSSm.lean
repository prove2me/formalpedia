-- Prove2me | solution 1 for GlobalTheory.TrCopy.isCopyFinDS_finPartDSSm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:53.026782+00:00
-- url     : https://prove2.me/submissions/983c2fe0-aa02-483c-a068-21c84b6fcf30

import Mathlib
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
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
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_88.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroDiscreteSeriesInfiniteHomStatement
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothVectorNeZeroOfDiscreteSeriesHomStatement
import Definitions.hex_7f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryRepEqFiniteSmoothPartTensorDis
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_d5.hex_78.Thm_GlobalTheory_AutMult_mem_homTensorPi
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin
import Theorems.hex_35.hex_3b.Thm_GlobalTheory_T_exists_ne_zero_discreteSeriesInfiniteHom
import Theorems.hex_22.hex_5d.Thm_GlobalTheory_T_exists_smoothVector_ne_zero_of_discreteSeriesHom
import Theorems.hex_95.hex_de.Thm_GlobalTheory_TrAct_toInf_apply_homDS
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Subrep
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
private theorem portHelperec9aceaf46f0 (h : ∀ g, ∀ v ∈ W, π g v ∈ W) : IsSubrep π W.topologicalClosure := ⟨W.isClosed_topologicalClosure, fun g _ hv => map_mem_closure (π g).continuous hv (h g)⟩
end Subrep
end GlobalTheory.AutomorphicL2Unitary
end
end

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
open scoped InnerProductSpace

theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : GA D V →* (H →L[ℂ] H)), IsIrrUnitary π → HasDSComp M π → ∀ hU : IsSubrep π ⊤, IsCopyFinDS (finPartDSSm M hU) M π ⊤ := by
  intro D V S M H _ _ _ π hπ hDS hU
  classical
  obtain ⟨Φ0, hΦ0, hne⟩ := GlobalTheory.T.exists_ne_zero_discreteSeriesInfiniteHom D V S M H π hπ hDS
  obtain ⟨Ψ0, hΨ0, hΨne⟩ := GlobalTheory.T.exists_smoothVector_ne_zero_of_discreteSeriesHom D V S M H π hπ.unitary hU ⟨Φ0, hΦ0⟩ (fun h => hne (congrArg Subtype.val h))
  let T : GlobalTheory.PRep.smoothPart (finPartDS M hU) →ₗ[ℂ] ContinuousMultilinearMap ℂ M.H H :=
    (homDS M π ⊤).subtype ∘ₗ (GlobalTheory.PRep.smoothPart (finPartDS M hU)).subtype
  have hT : ∀ w, T w ∈ homDS M π ⊤ := fun w => w.1.2
  refine ⟨T, mem_homTensorPi.2 ⟨fun _ _ => trivial, fun g w y => rfl, fun i g w y => (hT w).2 i g y⟩,
    Subtype.val_injective.comp Subtype.val_injective, ?_⟩
  have hinv : ∀ g, ∀ v ∈ Submodule.span ℂ {v | ∃ w y, v = T w y}, π g v ∈ Submodule.span ℂ {v | ∃ w y, v = T w y} := by
    intro g v hv
    refine (Submodule.span_le (p := (Submodule.span ℂ {v | ∃ w y, v = T w y}).comap (π g : H →ₗ[ℂ] H))).2 ?_ hv
    rintro _ ⟨w, y, rfl⟩
    refine Submodule.subset_span ⟨finPartDSSm M hU (toFin V g) w, fun τ => dsRep M τ (projArch D.sp.cm.sig V.gram (placeOf D τ) g) (y τ), ?_⟩
    have e1 : π g (T w y) = π (toInf V g : GA D V) (π (toFin V g : GA D V) (T w y)) := by
      conv_lhs => rw [← toInf_mul_toFin g]
      rw [map_mul]; rfl
    have e2 : π (toFin V g : GA D V) (T w y) = T (finPartDSSm M hU (toFin V g) w) y := rfl
    change π g (T w y) = _
    rw [e1, e2]
    exact GlobalTheory.TrAct.toInf_apply_homDS D V S M H π ⊤ _ (hT _) g y
  rcases hπ.irred.2 _ (GlobalTheory.AutomorphicL2Unitary.portHelperec9aceaf46f0 hinv) with h | h
  · exfalso
    refine hΨne (Subtype.ext (ContinuousMultilinearMap.ext fun y => ?_))
    have : T ⟨Ψ0, hΨ0⟩ y ∈ (Submodule.span ℂ {v | ∃ w y, v = T w y}).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, y, rfl⟩)
    rw [h, Submodule.mem_bot] at this
    simp only [ZeroMemClass.coe_zero, ContinuousMultilinearMap.zero_apply]
    exact this
  · exact h
