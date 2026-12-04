-- Prove2me | solution 1 for GlobalTheory.DvrDeg.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:13:55.367672+00:00
-- url     : https://prove2.me/submissions/bf90679d-c710-49c1-bdbb-5ccb0e691fca

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Theorems.hex_74.hex_18.Thm_GlobalTheory_DvrDeg_exists_isPullDeg
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_DvrDeg_exists_isPullQk_surj
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.DvrDeg
theorem _root_.solution : Known → ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (Pv : Out.PolAV (Sp V)) (DK : Out.DegPre K) (φ : DK.P.A.left ⟶ Pv.A.left), IsPolFibre (algebraMap V K) Pv DK.P φ → ∃ (DV : Out.DegPre V) (p : Out.IsPullDeg (algebraMap V K) DV DK), DV.P = Pv ∧ HEq (prj p) φ ∧ ∀ (k : ℕ) (q' : Out.QkPt DK (FractionRing K) k), DK.TauBimult → ∃ q, GlobalTheory.ArcPull.IsPullQk p q q' := by
  intro hK V K _ _ _ _ _ _ Pv DK φ h
  obtain ⟨DV, p, h₁, h₂⟩ := GlobalTheory.DvrDeg.exists_isPullDeg hK.laws.cube Pv DK φ h.2.1 h.2.2.symm
  exact ⟨DV, p, h₁, h₂, fun k q' _ => GlobalTheory.DvrDeg.exists_isPullQk_surj hK.laws.globalFns p q'⟩
end GlobalTheory.DvrDeg
