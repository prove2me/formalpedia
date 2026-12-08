-- Prove2me | solution 1 for GlobalTheory.LocMod.BoxModel.resT_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:11:09.987581+00:00
-- url     : https://prove2.me/submissions/a6c33914-59c4-413e-9eda-5372c74434d2

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_52.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelBoxProductOrthogonalSumTarget
import Theorems.hex_a1.hex_aa.Thm_GlobalTheory_LocMod_BoxModel_map_pr_mul
import Theorems.hex_96.hex_12.Thm_P2M_GlobalTheory_LocMod_BoxModel_rat_mul___e5a6cdfda5d3
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_MixModel_OrthDec_resT_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.BoxModel
open GlobalTheory.LocFlat.CFac
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Z n : Type} [Fintype Z] [DecidableEq Z] [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocMod.BoxModel
theorem _root_.solution (p : Place D k) {S X T L : HSp D} (o : OrthDec X T L) (FS : Frame k S.rank n) (FT : Frame k T.rank Z)
    (FL : Frame k L.rank Unit) (FX : Frame k X.rank (Z ⊕ Unit))
    (hβ : FX.β = fromCols (o.iA.map p.pr * FT.β) (o.iB.map p.pr * FL.β)) (x : Matrix (Z ⊕ Unit) n k) :
    o.resT S (p.up FS FX x) = (p.up FS FT x.toRows₁, p.up FS FL x.toRows₂) := by
  have h1 : ((1 : Matrix (Fin T.rank) (Fin T.rank) D.host.E)).map p.pr = 1 :=
    Matrix.map_one _ (map_zero (prH p)) (map_one (prH p))
  have h1' : ((1 : Matrix (Fin L.rank) (Fin L.rank) D.host.E)).map p.pr = 1 :=
    Matrix.map_one _ (map_zero (prH p)) (map_one (prH p))
  have h0 : ((0 : Matrix (Fin T.rank) (Fin L.rank) D.host.E)).map p.pr = 0 := Matrix.map_zero _ (map_zero (prH p))
  have h0' : ((0 : Matrix (Fin L.rank) (Fin T.rank) D.host.E)).map p.pr = 0 := Matrix.map_zero _ (map_zero (prH p))
  have hA : o.qA.map p.pr * FX.β = fromCols FT.β 0 := by
    rw [hβ, Matrix.mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_pr_mul, ← map_pr_mul, o.qA_iA, o.qA_iB,
      h1, h0, Matrix.one_mul, Matrix.zero_mul]
  have hB : o.qB.map p.pr * FX.β = fromCols 0 FL.β := by
    rw [hβ, Matrix.mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_pr_mul, ← map_pr_mul, o.qB_iA, o.qB_iB,
      h1', h0', Matrix.one_mul, Matrix.zero_mul]
  rw [OrthDec.resT_apply]
  refine Prod.ext ?_ ?_
  · change (rat o.qA : Matrix _ _ (AE D)) * (FX.β * x * FS.γ).map p.ι = (FT.β * x.toRows₁ * FS.γ).map p.ι
    rw [rat_mul_ι, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    congr 2
    conv_lhs => rw [← Matrix.fromRows_toRows x]
    rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  · change (rat o.qB : Matrix _ _ (AE D)) * (FX.β * x * FS.γ).map p.ι = (FL.β * x.toRows₂ * FS.γ).map p.ι
    rw [rat_mul_ι, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    congr 2
    conv_lhs => rw [← Matrix.fromRows_toRows x]
    rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
end GlobalTheory.LocMod.BoxModel
