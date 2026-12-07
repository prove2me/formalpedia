-- Prove2me | solution 1 for GlobalTheory.LowKillDelta.rderC_ptAt_delta_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:25.376749+00:00
-- url     : https://prove2.me/submissions/2fc7b2a7-1e04-4dde-9115-0255e8e147c7

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_55.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorFiniteDatumIsThetaVacuumOff
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_44.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweringPartKillsFockProductMinors
import Theorems.hex_42.hex_51.Thm_GlobalTheory_LowKillDelta_rderC_theta_eq_zero_any
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2b.hex_01.Thm_GlobalTheory_DatumFock_isFockVacAt_of_isThetaAt
import Theorems.hex_de.hex_8f.Thm_GlobalTheory_FinZeta_levVec_vacFin
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_99.hex_10.Thm_GlobalTheory_MinorHarmonic_laplacian_delta
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowKillDelta
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis GlobalTheory.FockKill
open scoped Real Classical
namespace GlobalTheory.LowKillDelta
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), ∀ i t σ s P cμ cη m om BW f₀ f c io, IsLiftDataC R F i t σ s P cμ cη m om BW f₀ f c io → ∀ τ, ∀ Z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.pMinus (R.MW i σ) τ, ∀ h, RderC R.θ (Wc D i) τ Z (fun g => thetaKO om h g (GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.ptAt R i σ BW f (deltaAtEmb D i σ))) = 0 := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F i t σ s P cμ cη m om BW f₀ f c io hL τ Z hZ h
  obtain ⟨hCore, -, -, -, -, hW, hBW, hLV, -⟩ := id hL
  have hf := (GlobalTheory.FinZeta.levVec_vacFin R F i t σ s P cμ cη m om BW f₀ f c io hL).1
  obtain ⟨⟨hψ, hv⟩, e, he, hth⟩ := hLV
  have ho := GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum he
  have hvac : ∀ τ, IsFockVacAt (heisO R.ψ (Vc D i) (Wc D i)) R.θ τ (cplxO 1 (cart (R.MW i σ) τ)) f := fun τ =>
    GlobalTheory.DatumFock.isFockVacAt_of_isThetaAt hψ.1.1 hv.inf ho.conj.infPart_eq ho.conj.conj.infPart_eq hth hv.theta hf (hv.fock τ)
  have hpq : ∀ ρ, pW D i ρ + qW D i ρ ≤ (Vc D i).rank := fun ρ =>
    (sig_sum _ (D.sp.W_sig _) (tauE D ρ)).trans_le ((D.sp.W_rank _ (Nat.le_add_left _ _) i.2).trans_le (r_le_V i))
  have hP := GlobalTheory.MinorHarmonic.laplacian_delta D (Wc D i).rank (Vc D i).rank (pW D i) (qW D i) (aPlAt D i σ) (aMiAt D i σ) hpq τ
  exact rderC_theta_eq_zero_any D R.ψ (Vc D i) (Wc D i) cμ (cμ * cη⁻¹) om hW R.θ hv.inf (D.sp.V_sig _) (D.sp.W_sig _)
    (R.BV i) (hCore.models.BV i) _ (R.MW i σ) (pW D i) BW hBW f hf hvac (deltaAtEmb D i σ) τ hP Z hZ h
end GlobalTheory.LowKillDelta
