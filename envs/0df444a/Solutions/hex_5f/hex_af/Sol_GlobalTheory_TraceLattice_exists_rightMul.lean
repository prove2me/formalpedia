-- Prove2me | solution 1 for GlobalTheory.TraceLattice.exists_rightMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:11.275597+00:00
-- url     : https://prove2.me/submissions/f026e19c-f2f4-418b-8ebd-970d282ebb53

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Theorems.hex_8f.hex_7c.Thm_GlobalTheory_TraceLattice_natCast_mem_half
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ec.hex_8d.Thm_GlobalTheory_DatumCoverAdjoint_span_image_sup_eq_top
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_DatumInverseCharacter_dvd_of_modN
import Theorems.hex_39.hex_15.Thm_GlobalTheory_DatumInverseCharacter_exists_adjoint
import Theorems.hex_04.hex_ce.Thm_GlobalTheory_DatumInverseCharacter_mem_of_modN
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_DatumInverseCharacter_modN_of_dvd
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_31.hex_58.Thm_GlobalTheory_HeckeTate_exists_adjoint
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_e9.hex_56.Thm_GlobalTheory_LevelGroupTest_natCast_mem_half
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_LevelIsometry_mem_of_modN
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_28.hex_6b.Thm_GlobalTheory_OnTies_dvd_pair_of_mem
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_SimLift_modN_of_dvd
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_95.hex_30.Thm_GlobalTheory_T_exists_completed_isometry_inducing_half_level_automorphism
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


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
open GlobalTheory GlobalTheory.TraceLattice
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.OnTies GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
namespace GlobalTheory.TraceLattice
theorem _root_.solution (γ : LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l) {n : ℕ} {rk : Bool} {x : Fin n → Dw.La}
    (hx : AdmX (l := l) rk x) : ∃ x' : Fin n → Dw.La, IsRightMul γ x x' ∧ AdmX (l := l) rk x' := by
  have hM₁ : 0 < l.M := by have := l.three_le; omega
  obtain ⟨g, -, hγ, -⟩ := GlobalTheory.T.exists_completed_isometry_inducing_half_level_automorphism _ _ Dw l γ
  obtain ⟨g', hg'⟩ := g.inv l.M hM₁
  obtain ⟨fa, hfa⟩ := exists_adjoint Dw (g.f l.M)
  obtain ⟨ga, hga⟩ := exists_adjoint Dw g'
  have hsurj : ∀ a, ∃ b, fa b - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La) := fun a =>
    ⟨ga a, mem_of_modN Dw (natCast_mem_half l).2 (modN_of_dvd Dw hM₁ fun v => by
      rw [map_sub, LinearMap.sub_apply, hfa, hga, ← map_sub]
      exact dvd_of_modN Dw a (hg' v).1)⟩
  refine ⟨fun b => fa (x b), fun b a => ?_,
    GlobalTheory.DatumCoverAdjoint.span_image_sup_eq_top (Mfr l) fa hsurj x _ hx⟩
  rw [hfa, map_smul, ← map_sub, ← smul_sub]
  exact dvd_pair_of_mem _ ((Submodule.Quotient.eq _).1 ((hγ a).trans (liftLa_spec γ a).symm))
end GlobalTheory.TraceLattice
