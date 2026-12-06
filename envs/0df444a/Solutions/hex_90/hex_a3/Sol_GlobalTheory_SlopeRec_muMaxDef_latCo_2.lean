-- Prove2me | solution 2 for GlobalTheory.SlopeRec.muMaxDef_latCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:23.79316+00:00
-- url     : https://prove2.me/submissions/26a3adac-d751-45e9-b7ef-d550bc37fb57

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_SlopeRec_latCo_bijective
import Theorems.hex_8a.hex_83.Thm_GlobalTheory_SlopeRec_latCo_le_iff
import Theorems.hex_c7.hex_21.Thm_GlobalTheory_SlopeRec_latCo_eq_bot_iff
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_SlopeRec_zl_latCo
import Theorems.hex_0a.hex_cc.Thm_GlobalTheory_AllWt_slopeMax_slopeMin_eq
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [StarRing K]
namespace GlobalTheory.SlopeRec
theorem _root_.solution (h : HasGram N) {L : Submodule (𝓞 K) V} (hL : L.FG) (h0 : L ≠ ⊥) :
    muMaxDef (Pi.basisFun K (Fin (cDim N))) (frameCo N) (latCo N L) = slopeMax_sq N L := by
  obtain ⟨b, hb, h1, -⟩ := exists_basis_co h
  rw [(slopeMax_slopeMin_eq hb hL h0).1, muMaxDef, muMaxDef, muMax, muMax]
  congr 4
  ext t
  constructor
  · rintro ⟨M, hM, hM0, rfl⟩
    obtain ⟨M, rfl⟩ := (latCo_bijective h).2 M
    exact ⟨M, (latCo_le_iff h).1 hM, mt (latCo_eq_bot_iff h).2 hM0, by rw [Formalism.HN.slope, Formalism.HN.slope, zl_latCo h1]⟩
  · rintro ⟨M, hM, hM0, rfl⟩
    exact ⟨latCo N M, (latCo_le_iff h).2 hM, mt (latCo_eq_bot_iff h).1 hM0,
      by rw [Formalism.HN.slope, Formalism.HN.slope, zl_latCo h1]⟩
end GlobalTheory.SlopeRec
