-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WignerShift.wigExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:55.732902+00:00
-- url     : https://prove2.me/submissions/05687336-73f7-4222-84b7-e1e5d9de5d49

import Mathlib
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
import Definitions.hex_4e.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGapStatement
import Definitions.hex_f1.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapContinuousRepStatement
import Definitions.hex_93.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapPolynomialOperatorStatement
import Definitions.hex_f0.hex_53.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapUpperBoundStatement
import Definitions.hex_02.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerPlusMinusDecompositionStatement
import Definitions.hex_86.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_UpdateEqUMinus
import Theorems.hex_06.hex_fb.Thm_GlobalTheory_CompanionTheory_WignerShift_update_eq_uPlus
import Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_WignerShift_update_eq_uMinus
import Theorems.hex_3a.hex_1e.Thm_Formalism_FourierDecayAlt_P_A6x9_hb3
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_d9.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_lower
import Theorems.hex_bb.hex_0c.Thm_GlobalTheory_T_type_exponents_consecutive_gap
import Theorems.hex_74.hex_21.Thm_GlobalTheory_T_wigEquiv_of_wigMap_of_isCRepOn
import Theorems.hex_d1.hex_54.Thm_GlobalTheory_T_wigLower_of_adjoint_norm_sq_lower_bound
import Theorems.hex_74.hex_a8.Thm_GlobalTheory_T_wigner_map_polynomial_operator
import Theorems.hex_0a.hex_cb.Thm_GlobalTheory_T_wigner_map_upper_bound
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_WigSh_exists_shifted_types_lower_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WignerShift
namespace GlobalTheory.CompanionTheory.WignerShift
theorem _root_.solution : WigExists := by
  intro k r z z' Wq _ _ _ π' u l n₀ b hz hz' hT hT' hπ hdec hl1 hlk hgap hb3 hb
  have hreg := GlobalTheory.T.type_exponents_consecutive_gap Wq k r z' π' u hz' hT' hπ hdec
  have h1 := abs_le.mp (hb l (Finset.mem_Icc.mpr ⟨hl1, hlk.le⟩))
  have h2 := abs_le.mp (hb (l + 1) (Finset.mem_Icc.mpr ⟨by omega, hlk⟩))
  have hn : (n₀ : ℝ) ≤ b := by linarith [h1.2, h2.1]
  obtain ⟨Vp, iP1, iP2, iP3, Vm, familyMassRatio, familyMassSecondLine, iM3, πp, πm, Ap, Am, hπp, hπm, hAp, hAm, hlow⟩ :=
    GlobalTheory.WigSh.exists_shifted_types_lower_bound Wq k r z' π' u l n₀ b hz' hT' hπ hreg hl1 hlk hgap hb hn
      (by linarith)
  rw [update_eq_uPlus] at hπp
  rw [update_eq_uMinus] at hπm
  exact ⟨{
    Wqp := Vp
    Wqm := Vm
    πp := πp
    πm := πm
    Ap := fun g => Ap (GlobalTheory.WigSh.omg k r z z' g)
    Am := fun g => Am (GlobalTheory.WigSh.omg k r z z' g)
    typeP := hπp
    typeM := hπm
    polyP := GlobalTheory.T.wigner_map_polynomial_operator Wq Vp k r z z' π' πp n₀ Ap hz hT hz' hT' hAp
    polyM := GlobalTheory.T.wigner_map_polynomial_operator Wq Vm k r z z' π' πm n₀ Am hz hT hz' hT' hAm
    equivP := GlobalTheory.T.wigEquiv_of_wigMap_of_isCRepOn Wq Vp k r z z' π' πp n₀ Ap hz hT hz' hT' hAp hπp.2.1
    equivM := GlobalTheory.T.wigEquiv_of_wigMap_of_isCRepOn Wq Vm k r z z' π' πm n₀ Am hz hT hz' hT' hAm hπm.2.1
    upperP := GlobalTheory.T.wigner_map_upper_bound Wq Vp k r z z' π' πp n₀ Ap hz hT hz' hT' hAp
    upperM := GlobalTheory.T.wigner_map_upper_bound Wq Vm k r z z' π' πm n₀ Am hz hT hz' hT' hAm
    lower := GlobalTheory.T.wigLower_of_adjoint_norm_sq_lower_bound Wq Vp Vm k r z z' b n₀ Ap Am hz hT hz' hT' hlow }⟩
end GlobalTheory.CompanionTheory.WignerShift
