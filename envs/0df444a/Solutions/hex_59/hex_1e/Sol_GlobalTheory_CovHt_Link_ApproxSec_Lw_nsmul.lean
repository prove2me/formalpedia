-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.ApproxSec.Lw_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:05.944518+00:00
-- url     : https://prove2.me/submissions/e6e1651d-3420-4b3c-ae94-47af651b6fe5

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_SeriesValue_ValAt_succ
import Theorems.hex_1b.hex_46.Thm_GlobalTheory_ShFam_FlagCpt_Lw_add
import Theorems.hex_e2.hex_47.Thm_GlobalTheory_ShFam_FlagCpt_Lw_zero
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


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
open NumberField IsDedekindDomain Filter Topology AlgebraicGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApproxSec
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
variable {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)
namespace GlobalTheory.CovHt.Link.ApproxSec
theorem _root_.solution (u : AllWt.Weight S.Dw) (τ : ℕ) : (Φ.C k).Lw (τ • u) = τ • (Φ.C k).Lw u := by
  induction τ with
  | zero => rw [zero_nsmul, zero_nsmul, FlagCpt.Lw_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, FlagCpt.Lw_add, ih]
end GlobalTheory.CovHt.Link.ApproxSec
