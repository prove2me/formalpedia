-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:21.297468+00:00
-- url     : https://prove2.me/submissions/387231d7-5f85-4bb2-828f-00d85f274c39

import Definitions.hex_f2.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolQuad
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_fpm
import Theorems.hex_1e.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopFormAll_of
import Theorems.hex_82.hex_be.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopInt_of
import Theorems.hex_f6.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHyp_mono
import Theorems.hex_3b.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of
import Theorems.hex_79.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_middle_all_levels_holds
import Theorems.hex_39.hex_54.Thm_Formalism_FourierDecayAlt_P_CutBP_residual_pairing_eq_self_pairing
import Theorems.hex_d7.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutBP_top_middle_all_levels_holds
import Theorems.hex_f9.hex_da.Thm_Formalism_FourierDecayAlt_P_JCTx6_Link2_ckOn_cutF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem nfPolQuadAll_of (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFPolQuadAll := by
  intro hA Cb
  obtain ⟨C1, H1⟩ := nFTopFormAll_of hMeas hApx hA Cb
  obtain ⟨C2, H2⟩ := nFTopInt_of hMeas hApx Cb
  refine ⟨max C1 C2, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH w hw hN ε hε
  have hH1 := nfHyp_mono hH (le_max_left C1 C2) hH.1
  have hH2 := nfHyp_mono hH (le_max_right C1 C2) hH.1
  refine ⟨H2 Wp Wq P p f A₀ p₀ χ Y N hH2 w hw hN ε hε, ?_⟩
  have hid : B.CkOn ⊤ (B.GV P.k P.r) (fun _ : B.Mat P.k P.r => ContinuousLinearMap.id ℂ Wq) := fun g₀ _ =>
    ⟨Set.univ, fun _ => ContinuousLinearMap.id ℂ Wq, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
  have hF := ckOn_fpm p p₀ hH.2.2.1 hid
  have hc := Formalism.FourierDecayAlt.P.JCTx6.Link2.ckOn_cutF p.T.base hH.1 hF ε
  rw [← residual_pairing_eq_self_pairing p hc hw.1]
  exact H1 Wp Wq P p f A₀ p₀ χ Y N hH1 w hw hN ε hε
end
end Formalism.FourierDecayAlt.P.CutBP
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
theorem solution (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFPolFormAll := by
  exact nfPolFormAll_of (nfPolQuadAll_of hMeas hApx) pairing_middle_all_levels_holds top_middle_all_levels_holds
