-- Prove2me | solution 1 for GlobalTheory.PSpaceDeg.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:04.400412+00:00
-- url     : https://prove2.me/submissions/a7461f77-c73c-4275-84d6-6004e3695a5a

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudy
import Definitions.hex_2a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFubiniStudyDensityEqOne
import Definitions.hex_39.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianDeterminantRealPart
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_7b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceOrderArithVarietyFubiniStudyDegre
import Theorems.hex_95.hex_7d.Thm_GlobalTheory_PSpaceDeg_isArithVar
import Theorems.hex_e9.hex_a8.Thm_GlobalTheory_PSpaceDeg_card_ringHom
import Theorems.hex_ea.hex_6b.Thm_GlobalTheory_PSpaceDeg_degree_hermitian_O_one_projective
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PSpaceDeg
namespace GlobalTheory.PSpaceDeg
theorem _root_.solution : ∀ (k : Type) [CommRing k] [IsDomain k] [CharZero k] [Module.Finite ℤ k] (D : ℕ),
    IsArithVar (PSpace.str k D) D ∧ gdeg (ProjSpace.hermitianTwistingSheaf k D) D = Nat.card (k →+* ℂ) ∧
      Nat.card (k →+* ℂ) = Module.finrank ℤ k :=
  fun k _ _ _ _ D => ⟨isArithVar k D, degree_hermitian_O_one_projective k D, card_ringHom k⟩
end GlobalTheory.PSpaceDeg
