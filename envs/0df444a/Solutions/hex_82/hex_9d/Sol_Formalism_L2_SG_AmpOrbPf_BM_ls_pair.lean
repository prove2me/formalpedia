-- Prove2me | solution 1 for Formalism.L2.SG.AmpOrbPf.BM.ls_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:43:28.314792+00:00
-- url     : https://prove2.me/submissions/a3589f0f-46bc-40d1-b1ec-e6db6cfe34e5

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Theorems.hex_87.hex_44.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_DD_smooth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_2c.hex_64.Thm_Formalism_L2_SG_AmpOrbPf_c_ne_zero
import Theorems.hex_f6.hex_57.Thm_Formalism_L2_SG_AmpOrbPf_lowest_K_type_unit
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_SG_AmpOrbPf_side_pair
import Theorems.hex_93.hex_43.Thm_Formalism_MainNotions_BridgeCS3d_c_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.dupNamespace false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AmpOrbPf Formalism.L2.SG.AmpOrbPf.BM
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.AmpOrbPf
namespace Formalism.L2.SG.AmpOrbPf.BM
theorem _root_.solution (hI : CompanionTheory.D.Upq.BesselFunctionalConstruction.Inputs) (hAt : CompanionTheory.Lime.BM.AtFormAdmOne)
    {D : D7} {τ : D.what₂.Tau} {w w' : D.what₂.Word} {θ : ℝ} {W : LocW D.R.k D.R.rS}
    {lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A : LocS W} (hW : GoodW D τ w w' θ W) (hA : GoodS D lam A)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w') {h : ℝ} (hg : Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) lam h)
    (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h) :
    ∃ (l : A.H → W.Wp) (l' : A.H → W.Wq),
      PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z
        (psi D.R.k D.R.rS W.z (toBessel D τ w w' θ W lam A hW hA hT hT').c) A.σ W.π l ∧
      PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z'
        (psi D.R.k D.R.rS W.z' (toBessel D τ w w' θ W lam A hW hA hT hT').c) A.σ W.π' l' ∧
      Formalism.MainNotions.S.Pv.AmpDD.OnePlaceKF (toBessel D τ w w' θ W lam A hW hA hT hT') h W.μG
        (((‖A.v0‖⁻¹ : ℝ) : ℂ) • A.v0) l l' := by
  set L := toBessel D τ w w' θ W lam A hW hA hT hT' with hL
  obtain ⟨h1, h2⟩ := side_pair hW hA hT hT' hg hok
  obtain ⟨l, hl, hla, -⟩ := hAt hI _ _ _ _ h _ A.σ _ W.Wp _ _ _ _ _ _ _ _ h1
  obtain ⟨l', hl', hla', -⟩ := hAt hI _ _ _ _ h _ A.σ _ W.Wq _ _ _ _ _ _ _ _ h2
  have hKS : PI.KFinSmooth := hI.2.2.1
  have hw0 := lowest_K_type_unit hA
  have hDDs : ∀ x ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp A.σ (((‖A.v0‖⁻¹ : ℝ) : ℂ) • A.v0),
      x ∈ PI.UpqRep.smoothVecs (k := D.R.k) (r := D.R.rS) A.σ :=
    Formalism.FourierDecayAlt.P.DDSmoothness.DD_smooth hKS hA.1 hA.2.1 hw0
  have hG : IsHaarOn (UH (Hpk D.R.k D.R.rS)) W.μG := hW.2.2.2.2.2.2.1
  refine ⟨l, l', hl, hl', ⟨⟨hg, hok, c_ne_zero D, hw0, hG, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x hx v hv
    exact (hla x (hDDs x hx) v (Or.inl hv)).2
  · intro x hx v hv
    exact (hla' x (hDDs x hx) v (Or.inl hv)).2
  · intro x hx v hv
    exact (hla x (hDDs x hx) v (Or.inr hv)).2
  · intro x hx v hv
    exact (hla' x (hDDs x hx) v (Or.inr hv)).2
end Formalism.L2.SG.AmpOrbPf.BM
