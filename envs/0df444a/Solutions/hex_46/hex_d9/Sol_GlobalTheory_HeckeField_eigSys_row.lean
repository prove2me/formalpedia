-- Prove2me | solution 1 for GlobalTheory.HeckeField.eigSys_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:40:58.776872+00:00
-- url     : https://prove2.me/submissions/1ca632ee-2ef8-4b0a-981b-af811fcb96c0

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenCompatibleOfBadSet
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_e1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpace
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_4d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicAtStandardWeylElement
import Theorems.hex_93.hex_70.Thm_GlobalTheory_HeckeField_mult_mono
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_HeckeField_levTriv_eq
import Theorems.hex_fe.hex_2b.Thm_GlobalTheory_HeckeField_hkDat_iff
import Theorems.hex_bd.hex_44.Thm_GlobalTheory_HeckeField_parabolic_at_standard_weyl_element
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_bc.hex_40.Thm_GlobalTheory_EigRows_heckeOn_partR
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_EigRows_partR_le_partFull
import Theorems.hex_f3.hex_9f.Thm_GlobalTheory_EigRows_partR_ne_bot
import Theorems.hex_fd.hex_ac.Thm_GlobalTheory_HeckeParts_mult_mono
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_HeckeParts_triv_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_LocM_Per_Rel_elt
import Theorems.hex_c5.hex_d7.Thm_GlobalTheory_ProjectedLift_mult_mono
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_4b.hex_2e.Thm_GlobalTheory_TwInputs_Eig_Low_offPg
import Theorems.hex_31.hex_40.Thm_GlobalTheory_TwInputs_Eig_low_SbD
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeField
open Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RatSide
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.HeckeField
theorem _root_.solution {R : RealDat3 D A3 Ks} {F : Face D A3.A} {X0} (Y : GlobalTheory.Mem.R3.Read (A3 := A3) R.toRealDat F X0)
    (hL : R.toLevCh.Is A3.A.μ0) (hθ : IsInfFam R.θ) {i : Fin D.R.m} {σ : D.what₂.FT} (h : D.what₂.isot (i.1 + 1) σ ≠ ⊥) :
    EigSys R.C i fun k P => GlobalTheory.EigRows.rowEig Y i σ P (GlobalTheory.EigRows.diagLab D.R.r k) := by
  obtain ⟨U, hU, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (GlobalTheory.EigRows.partR_ne_bot Y h)
  unfold EigSys
  rw [← parabolic_at_standard_weyl_element (A3 := A3) R.toRealDat]
  refine ⟨R.θ, hθ, R.MW i (sg0 D A3.A), U, mult_mono _ _ (fun k hk => ?_) (GlobalTheory.EigRows.partR_le_partFull Y ∅ i σ hU).1, h0, ?_⟩
  · rw [← levTriv_eq hL i] at hk
    exact GlobalTheory.HeckeParts.triv_le (V := Wc D i) (β := R.βW i) (R.levL F false (sg0 D A3.A)) k hk
  · rintro Rr a ⟨k, P, α, hd, rfl⟩
    have hd' := (hkDat_iff hL).2 hd
    exact GlobalTheory.EigRows.heckeOn_partR Y hL i ((GlobalTheory.TwInputs.Eig.low_SbD D).offPg hL hd'.offS) hd'.le hd'.elt hd'.reps σ hU
end GlobalTheory.HeckeField
