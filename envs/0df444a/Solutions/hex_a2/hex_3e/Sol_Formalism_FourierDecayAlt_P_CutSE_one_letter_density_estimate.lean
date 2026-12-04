-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.one_letter_density_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:04:47.364018+00:00
-- url     : https://prove2.me/submissions/8210f443-7a9a-4134-85bf-61b7918c90ca

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_18.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_clsE_lc
import Theorems.hex_a8.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_clsE_op
import Theorems.hex_2f.hex_63.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_core
import Theorems.hex_f7.hex_a3.Thm_Formalism_FourierDecayAlt_P5_sfinite_of_isHaarOn
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open OneLetterPf
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hL : LeibnizCls) (hS : DensSmoothCls) : OneLetterDens := by
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl le hre
  have : SFinite μ := sfinite_of_isHaarOn _ μ hD.2.1
  have hY : conj le.pt = le.pt := Complex.conj_eq_iff_im.mpr hre
  refine ⟨if le.plus then -1 else 1, !le.plus, 1, 0, fun u v hu hv c hc t ht => ?_⟩
  have hS' := fun (x y : Ix S → RadSp P.k P.r z z' π π') (hx : ∀ b, x b ∈ ClsE S P z z' π π' X L st l0 D l)
      (hy : ∀ b, y b ∈ ClsE S P z z' π π' X L st l0 D l) =>
    hS Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl x y hx hy c hc
  exact core X L hD.2.2.1 μ hD.2.1 l le hY (ClsE S P z z' π π' X L st l0 D l)
    (fun j Φ hΦ => clsE_op P z z' π π' X L st l0 D l j hΦ)
    (clsE_lc P z z' π π' X μ L st l0 D hD hz hz' hπ hπ' l) c t ht
    (fun x y hx hy b => (hS' x y hx hy).2 t ht b)
    (fun x y hx hy => (((hS' x y hx hy).1 1).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds ht)).differentiableAt (by norm_num))
    (fun x y hx hy => hL Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl x y hx hy c hc t ht)
    u v hu hv
end Formalism.FourierDecayAlt.P.CutSE
