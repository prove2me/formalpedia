-- Prove2me | solution 1 for GlobalTheory.QLawPf.model_of_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:20.803727+00:00
-- url     : https://prove2.me/submissions/c327ef68-4b68-4fc7-930f-ebce0d8ec9ca

import Mathlib
import Definitions.hex_cd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIteratedQuotientIntegralFinsetSum
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepAdelicIntegralFiniteTwistPlacesStatement
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawAtTwistOfFactorisation
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_a5.hex_25.Thm_GlobalTheory_BiComb_exists_isOne
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_QLawPf_vac_single
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_T_integralIndicator_gives_localVacuum_splitPlace
import Theorems.hex_0b.hex_f2.Thm_MassDataMassesW_NRatW_std
import Theorems.hex_3d.hex_8f.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_unit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Vac Moves InK Lat Pl latV idAt idOff intAt grpAt grpOff MxAt hand0 SplitPt extS extT)
noncomputable section
open GlobalTheory GlobalTheory.QLawPf
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
variable {t : Tup c} {j σ : ℕ} {h : j + 2 * (σ + 1) + 2 = D.R.m} {χz : (AE D)ˣ →* Circle}
namespace GlobalTheory.QLawPf
theorem _root_.solution (hc : c.Is) (hv : v.Is) (Q : QAt v χ) (n : ℕ) (hn : n + 1 < D.R.m) (d : ℕ) (h₀ : n + (d + 1) = Q.s + 1)
    (h₁ : n + 1 + d = Q.s + 1) {P : Pl D → Prop} (hP : P Q.q.v) {f : WO (c.V n) (c.V (n + 1)) → ℂ}
    (hf : Vac c.ψ _ _ (v.N n) (v.N (n + 1)) P f) :
    ∃ T O, (ofSplit Q.q).IsModel c.ψ (Q.FY n (d + 1) h₀) (Q.FY (n + 1) d h₁) T ∧ IsOne O ∧ T O = f := by
  obtain ⟨T, hT, hO⟩ := (GlobalTheory.T.integralIndicator_gives_localVacuum_splitPlace D Q.k Q.q Q.unit _ _ _ _ (Q.FY n (d + 1) h₀) (Q.FY (n + 1) d h₁) c.ψ Q.ψk hc.std Q.char
    Q.cond _ _ (hv.sd n (by omega)) (hv.sd (n + 1) hn) (Q.latY _ _ _) (Q.latY _ _ _)).2 f
    (vac_single hc.std (hv.sd n (by omega)) (hv.sd (n + 1) hn) hP hf)
  obtain ⟨O, h1⟩ := GlobalTheory.BiComb.exists_isOne (k := Q.k) (Q.X (n + 1) ⊕ Fin d) (Q.X n ⊕ Fin (d + 1))
  exact ⟨T, O, hT, h1, hO O h1⟩
end GlobalTheory.QLawPf
