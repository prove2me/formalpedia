-- Prove2me | solution 1 for GlobalTheory.RowLeftInv.even_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:59:32.242049+00:00
-- url     : https://prove2.me/submissions/69203851-accd-4147-8c3a-c3d0982a415b

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatBFSource
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnermostIntegrandLeftPeriodInvariantLargeDepth
import Theorems.hex_62.hex_42.Thm_GlobalTheory_RowLeftInv_rowGrp_even
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_RowLeftInv_biL_conAt
import Theorems.hex_5c.hex_b2.Thm_GlobalTheory_RowLeftInv_handAt_contAut
import Theorems.hex_b2.hex_9f.Thm_GlobalTheory_RowLeftInv_even_first
import Theorems.hex_40.hex_50.Thm_GlobalTheory_RowLeftInv_even_second
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_62.hex_13.Thm_GlobalTheory_CharLaws_mem_besGrp
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowLeftInv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {t : T} {M : GlobalTheory.FunObj.Vol G} (hM : M.Is t)
namespace GlobalTheory.RowLeftInv
theorem _root_.solution (Φ : SchDown G t) (hΦ : ∀ j, IsThetaFunO W.ψ _ _ (Φ j)) (h : Pts G) (i σ : ℕ)
    (hi : i + 2 * (σ + 1) + 2 = D.R.m) (r) (hr : r ∈ rowGrp G (i + 1 + 1)) (ψ : GA D (G.V (.top i)) → ℂ)
    (hψ : GlobalTheory.Unf.IsContAut _ ψ) :
    biL W M t (i + 1 + 1) (biL W M t i ψ (conAt W hM Φ (Function.update h (i + 1 + 1) (r * h (i + 1 + 1))) i))
        (conAt W hM Φ (Function.update h (i + 1 + 1) (r * h (i + 1 + 1))) (i + 1 + 1)) =
      biL W M t (i + 1 + 1) (biL W M t i ψ (conAt W hM Φ h i)) (conAt W hM Φ h (i + 1 + 1)) := by
  have hi' : i + 1 + 1 + 2 * σ + 2 = D.R.m := by omega
  rw [rowGrp_even (i + 1 + 1) σ hi'] at hr
  obtain ⟨n, hn, a, rfl⟩ := (GlobalTheory.CharLaws.mem_besGrp _ _ r).1 hr
  rw [even_first W hM Φ hΦ h i σ hi hi' n hn a ψ hψ]
  refine even_second W hM Φ hΦ h (i + 1 + 1) σ hi' n hn a _ ?_
  rw [biL_conAt W hM i σ hi Φ hΦ ψ hψ]
  exact handAt_contAut W hM _ _ _ Φ hΦ ψ hψ _ _ _
end GlobalTheory.RowLeftInv
