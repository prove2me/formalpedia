-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTw.thTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:18:33.517822+00:00
-- url     : https://prove2.me/submissions/f34b8443-cae7-4779-9fbe-c655750ad4fd

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_CompanionTheory_ThTw_th_unip
import Theorems.hex_40.hex_f3.Thm_GlobalTheory_CompanionTheory_ThTw_th_weyl
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_CompanionTheory_ThTw_th_levi
import Theorems.hex_5e.hex_83.Thm_GlobalTheory_CompanionTheory_ThTw_St_mul
import Theorems.hex_cf.hex_96.Thm_GlobalTheory_CompanionTheory_ThTw_ratGen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_CompanionTheory_ThTw_gl_levi
import Theorems.hex_62.hex_bc.Thm_GlobalTheory_CompanionTheory_ThTw_gl_unip
import Theorems.hex_b7.hex_c3.Thm_GlobalTheory_CompanionTheory_ThTw_gl_weyl
import Theorems.hex_3a.hex_be.Thm_GlobalTheory_CompanionTheory_ThTw_nzx_sh_inj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.EisCovar PositivityTheory.GramSchwartzFunctions.EC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTw
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.ThTw
theorem _root_.solution : ThTwist := by
  intro D n ρ p hn M m ψ hψ b₀ hb χ hχ θ hθ Ω hΩ γ hγ z x y z' x' y' e
  have hS : St M ψ b₀ Ω γ := by
    refine ratGen D p (St M ψ b₀ Ω) (fun _ _ => St_mul) ?_ ?_ ?_ γ hγ
    · intro g a ha hg h z x y
      exact ⟨z, _, _, gl_levi M g (glR a ha) hg z x y, th_levi hχ hΩ g a ha hg h z x y⟩
    · intro g b hb' hg h z x y
      exact ⟨_, _, y, gl_unip M g (rat b) hb' hg z x y, th_unip hψ hΩ g b hb' hg h z x y⟩
    · intro g hg h z x y
      exact ⟨_, _, _, gl_weyl M g hg z x y, th_weyl hψ hb hθ m hΩ g hg h z x y⟩
  obtain ⟨z2, x2, y2, e2, t2⟩ := hS 1 z x y
  have e3 : M.nzx z' x' * M.sh y' = M.nzx z2 x2 * M.sh y2 := mul_right_cancel (e.symm.trans e2)
  obtain ⟨rfl, rfl, rfl⟩ := nzx_sh_inj M e3
  rw [t2, mul_one]
end GlobalTheory.CompanionTheory.ThTw
