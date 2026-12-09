-- Prove2me | solution 1 for GlobalTheory.LeviOrb.hasQuotInt_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:39.585483+00:00
-- url     : https://prove2.me/submissions/53683cfc-9dd0-4692-b7eb-2e41706a9751

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_f9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerRegularLeviCommutativeNoncompactStatement
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_74.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolicStatement
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationCoefficientsInvariantStatement
import Definitions.hex_56.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompactStatement
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishingStatement
import Definitions.hex_14.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingProjectionStatement
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModel
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_T_levi_monotone_in_parabolic
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_T_regular_semisimple_test_vanishing
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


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
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviOrb
variable {D : D7} {V : HSp D}
namespace GlobalTheory.LeviOrb
theorem _root_.solution (hTC : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V)
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ)
    (hF : IsTestFin T U μf ff) (hμ : ∀ v, (μf v).IsHaarMeasure)
    (hH : GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.HypH (k := fun v : T.S => ResF v.1) T.τ) (Φ : WittFrame V) (P : Finset (SV (wittIndex V)))
    (hP : IsPar P) (γ : GF V) (hγ : IsRegSS γ.1.1) (hγP : rat V γ ∈ Φ.levi D.sp.cm (AF D.host.F) P)
    (Q : Finset (SV (wittIndex V))) (hQ : Q ∈ parF (aP P) ∅) (hQ0 : Q ≠ ∅) (C : GAd D.sp.cm.sig V.gram → ℂ) (hc : Continuous C)
    (hi : LeftInv (cent (rat V γ)) C)
    (hn : ∀ u ∈ Q, ∀ hW : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.IsIsotropic V (Φ.sub u), LeftInv (NA (IsoFlag.single hW)) C)
    (dg : Measure (∀ v : T.S, GLoc D.sp.cm.sig V.gram v)) [dg.IsHaarMeasure]
    (dt : Measure (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ)))) [dt.IsHaarMeasure] :
    HasQuotInt (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ))) dt dg (fun x => C (embAt D.sp.cm.sig V.gram T.S x) *
      ∏ v : T.S, ff v ((x v)⁻¹ * proj D.sp.cm.sig V.gram v (rat V γ) * x v)) 0 := by
  obtain ⟨hQpar, hQle, -⟩ := mem_parF.1 hQ
  obtain ⟨u, hu⟩ := Finset.nonempty_of_ne_empty hQ0
  have hu0 : u ≠ 0 := fun h => hQpar.1 (h ▸ hu)
  have hvec : vec u ∈ aP P := hQle (Submodule.subset_span ⟨u, hu, rfl⟩)
  exact GlobalTheory.T.regular_semisimple_test_vanishing hTC D V T U μf ff hF hμ hH Φ u γ hu0 hγ (GlobalTheory.T.levi_monotone_in_parabolic D V Φ (AF D.host.F) P hP u hvec hγP) C hc
    hi (hn u hu) dg dt
end GlobalTheory.LeviOrb
