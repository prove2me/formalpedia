-- Prove2me | solution 1 for GlobalTheory.AscFin.piecesFB_is_and_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:52:54.291756+00:00
-- url     : https://prove2.me/submissions/7ab6ab21-6b71-4fad-9ce8-03538ec406fc

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesFiniteAdelicLatticesStatement
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialFourierJacobiStepStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCorePieceNonzeroVacuumStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepPiecesAdmissibleSplits
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_84.hex_92.Thm_GlobalTheory_T_fourierJacobiToBessel_lattice_splits
import Theorems.hex_68.hex_ab.Thm_GlobalTheory_T_fourierJacobiToBessel_pieces_mutual_annihilators
import Theorems.hex_77.hex_18.Thm_GlobalTheory_T_genericCharacter_trivial_fourierJacobi_step
import Theorems.hex_3f.hex_81.Thm_GlobalTheory_T_jacobi_to_bessel_core_piece_nonzero_vacuum
import Theorems.hex_52.hex_96.Thm_GlobalTheory_T_jacobi_to_bessel_pieces_finite_adelic_lattices
import Theorems.hex_93.hex_96.Thm_GlobalTheory_T_jacobi_to_bessel_pieces_mutual_annihilators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin
namespace GlobalTheory.AscFin
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ σ (h : 2 * (σ + 1) + 2 ≤ D.R.m) (h' : 2 * σ + 2 ≤ D.R.m), (pcFB W F σ h h').Is (F.dJ (σ + 1) h) (F.dB σ h') (xFB F σ h') W.ψ ∧ Splits (F.dJ (σ + 1) h) (F.dB σ h') (pcFB W F σ h h') (xFB F σ h') 0 W.ψ (latRow G (2 * σ + 2)) := by
  intro D hq T L μ0 hL sc G W M hM F hF σ h h'
  obtain ⟨f1, f2, f3, f4⟩ := GlobalTheory.T.jacobi_to_bessel_pieces_finite_adelic_lattices D hq T L μ0 hL sc G W M hM F hF σ h h'
  obtain ⟨g1, g2, g3⟩ := GlobalTheory.T.fourierJacobiToBessel_pieces_mutual_annihilators D hq T L μ0 hL sc G W M hM F hF σ h h'
  obtain ⟨b1, b2⟩ := GlobalTheory.T.jacobi_to_bessel_pieces_mutual_annihilators D hq T L μ0 hL sc G W M hM F hF σ h h'
  exact ⟨⟨f1, g1, f2, f3, g2, g3, b1, b2, GlobalTheory.T.genericCharacter_trivial_fourierJacobi_step D hq T L μ0 hL sc G W M hM F hF σ h h', f4, GlobalTheory.T.jacobi_to_bessel_core_piece_nonzero_vacuum D hq T L μ0 hL sc G W M hM F hF σ h h'⟩,
    GlobalTheory.T.fourierJacobiToBessel_lattice_splits D hq T L μ0 hL sc G W M hM F hF σ h h'⟩
end GlobalTheory.AscFin
