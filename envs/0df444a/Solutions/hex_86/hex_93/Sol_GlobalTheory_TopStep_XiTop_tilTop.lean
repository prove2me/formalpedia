-- Prove2me | solution 1 for GlobalTheory.TopStep.XiTop_tilTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:22.970148+00:00
-- url     : https://prove2.me/submissions/9eb12d27-a74b-4f44-a6bf-93c177710a99

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Theorems.hex_00.hex_62.Thm_GlobalTheory_TopStep_frsF_tilTop_g
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_TopStep_frsF_tilTop_Q
import Theorems.hex_50.hex_96.Thm_GlobalTheory_TopStep_locTop_inv
import Theorems.hex_14.hex_85.Thm_GlobalTheory_TopStep_repY_int
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_TopStep_locTop_tilFr
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_TopStep_exists_of_isLiftFr
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_dc.hex_1a.Thm_GlobalTheory_TopStep_qOf_notMem_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
variable {Ch sel mu cst}
namespace GlobalTheory.TopStep
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hm : R.m = m2 + 2) (hc : cst.Ok) (H : TilOk Pr sel mu u)
    (p : ChPt (R := R) sel mu u (m2 + 1)) {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N)
    (d : RowPt Pr R sel mu) : XiTop Ch sel mu cst m2 p Y (tilTop H d) = XiCpl2 Ch sel mu cst m2 p Y d := by
  funext x
  unfold XiTop XiCpl2
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun P _ => ?_)
  rw [← locTop_tilFr H]
  by_cases hP : P.1 ∈ Pr.vGs
  · obtain ⟨κ, hκ, e⟩ := exists_of_isLiftFr (tilFr_isLiftFr H d P) (liftFr_spec (tilQ sel mu u d).2 P)
    rw [frsF_tilTop_g H d P hP, ← locTop_inv hm hc hP (qOf_notMem_sq hX hPr hP) κ hκ (inFr _ (tilFr H d P) x) (repY_int p hY hP), e]
    congr 1
    refine LinearMap.ext fun v => ?_
    show _ = κ.1 (κ.1.symm _)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · rw [frsF_tilTop_Q H d P hP]
end GlobalTheory.TopStep
