-- Prove2me | solution 1 for GlobalTheory.CovTop.DefSizes.r_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:27:09.053025+00:00
-- url     : https://prove2.me/submissions/cc767c9e-34b6-4e50-8ec7-1376f37259a5

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBoundStatement
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDimensionLogBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.DefSizes
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
namespace GlobalTheory.CovTop.DefSizes
theorem _root_.solution {PP A : ℝ} (hH : HostNum D L PP A 1) : (D.R.r : ℝ) * D.R.r * L.sc.L ≤ L.sc.b := by
  obtain ⟨⟨-, hL, -, -⟩, hf, -, -, -, -, -, -, -, -, ⟨-, -, hpol⟩, hroom, -⟩ := hH
  rw [Real.rpow_one] at hroom
  have hf' : (8 : ℝ) ≤ D.R.f := by exact_mod_cast hf
  have hnV : (D.R.r : ℝ) ≤ D.R.nV := by exact_mod_cast (by unfold Ranks.nV; omega : D.R.r ≤ D.R.nV)
  have h0 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _
  have h1 : (D.R.r : ℝ) * D.R.r * L.sc.L ≤ D.R.f * D.R.r * D.R.nV * L.sc.L := by
    have : (D.R.r : ℝ) * D.R.r ≤ D.R.r * D.R.nV := mul_le_mul_of_nonneg_left hnV h0
    have h2 : (0 : ℝ) ≤ D.R.r * D.R.nV := by positivity
    have h3 : (D.R.r : ℝ) * D.R.r ≤ D.R.f * (D.R.r * D.R.nV) := by nlinarith
    have hL0 : (0 : ℝ) ≤ L.sc.L := by linarith
    nlinarith
  linarith
end GlobalTheory.CovTop.DefSizes
