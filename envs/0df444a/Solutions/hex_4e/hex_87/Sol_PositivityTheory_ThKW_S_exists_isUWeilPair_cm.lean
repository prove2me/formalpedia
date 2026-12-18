-- Prove2me | solution 1 for PositivityTheory.ThKW.S.exists_isUWeilPair_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:48:47.416763+00:00
-- url     : https://prove2.me/submissions/3ece63da-902d-4588-a9fd-a0d4069efc92

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_d7.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ExistsWeilTransportAdelicSchwartzCmExtensionImpo
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_TransportedWeilDatumCMPreservesSchwartzHeisenber
import Definitions.hex_53.hex_c0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_WeilDatumTransportCmPreservesAdmissibleFormsImpo
import Definitions.hex_70.hex_bd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_IsUnitaryOnWeilDatumTransportAdelicSchwartz2
import Definitions.hex_cb.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ContinuousTransportWeilDatumCmExtensionImports
import Definitions.hex_8f.hex_35.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_TargetDoubling
import Definitions.hex_b2.hex_61.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsDblTarget
import Definitions.hex_21.hex_a4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsIsUWeilPairCm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9e.hex_58.Thm_GlobalTheory_T_continuous_transport_weil_datum_cm_extension
import Theorems.hex_4e.hex_32.Thm_GlobalTheory_T_exists_weilTransport_adelicSchwartz_cmExtension
import Theorems.hex_ea.hex_aa.Thm_GlobalTheory_T_isUnitaryOn_weilDatum_transport_adelicSchwartz
import Theorems.hex_8b.hex_a9.Thm_GlobalTheory_T_transportedWeilDatum_CM_preserves_schwartz_heisenberg
import Theorems.hex_90.hex_23.Thm_GlobalTheory_T_weilDatumTransport_cm_preserves_admissibleForms
import Theorems.hex_84.hex_e2.Thm_GlobalTheory_WeilSchrodinger_isUSplitting_inl
import Theorems.hex_81.hex_df.Thm_GlobalTheory_WeilSchrodinger_isUSplitting_inr
import Theorems.hex_96.hex_8d.Thm_GlobalTheory_WeilSchrodinger_transD_e
import Theorems.hex_a9.hex_1d.Thm_PositivityTheory_ThKW_S_exists_dbl_target
import Theorems.hex_2c.hex_fd.Thm_PositivityTheory_ThKW_dblS_of_dblT
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.ThKW.S
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ → PositivityTheory.ThKW.LatH σ JS JT ξ₀ →
      ∀ (χS χT : (AF F ⊗[F] E)ˣ →* Circle), Formalism.IndefR.DatumF.IsHeckeCharF χS → Formalism.IndefR.DatumF.IsHeckeCharF χT →
        Formalism.IndefR.DatumF.ResEtaF χS nS → Formalism.IndefR.DatumF.ResEtaF χT nT →
        ∀ ω, Formalism.IndefR.DatumF.IsWeilDatumOF σ JS JT (fun w : InfinitePlace F => (B.emb w).1) ξ₀ B.ψ χS χT ω →
        ∀ (JA : Matrix (Fin nT) (Fin nT) E) (JB : Matrix (Fin nS) (Fin nS) E) (ξ : AF F ⊗[F] E), JA = JTᵀ →
          ξ • incM F JB = incM F (ξ₀ • JS⁻¹) →
          ∀ (κ : Type) [Fintype κ] (co : Darboux (symp (cA σ) ξ (incM F JA) (incM F JB)) κ),
            (∀ x : Matrix (Fin nT) (Fin nS) E, ∃ y z : κ → F,
              co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
            ∃ om, IsUWeilPair (cA σ) (adeleClass F) B.ψ ξ (incM F JA) (incM F JB) co χT χS om := by
  intro F E _ _ _ _ _ σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ hLat χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ _ co hrat
  obtain ⟨om, hom⟩ := GlobalTheory.T.exists_weilTransport_adelicSchwartz_cmExtension F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat
  have h2 := GlobalTheory.T.transportedWeilDatum_CM_preserves_schwartz_heisenberg F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have h3 := GlobalTheory.T.weilDatumTransport_cm_preserves_admissibleForms F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have h4 := GlobalTheory.T.isUnitaryOn_weilDatum_transport_adelicSchwartz F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have h5 := GlobalTheory.T.continuous_transport_weil_datum_cm_extension F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have h6 := PositivityTheory.ThKW.dblS_of_dblT PositivityTheory.ThKW.S.exists_dbl_target F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ hLat χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have h7 := PositivityTheory.ThKW.S.exists_dbl_target F E σ B hB nS nT JS JT hS hT ξ₀ hξ₀ hσ hLat χS χT cS cT rS rT ω hω JA JB ξ hA hBm κ co hrat om hom
  have hsp : IsUSplitting (adeleClass F) B.ψ co (actAB (cA σ)) om := ⟨⟨h2.1, h2.2, h3⟩, h4, h5⟩
  exact ⟨om, ⟨GlobalTheory.WeilSchrodinger.isUSplitting_inr hsp, h6⟩,
    ⟨GlobalTheory.WeilSchrodinger.transD _ co, GlobalTheory.WeilSchrodinger.transD_e co, GlobalTheory.WeilSchrodinger.isUSplitting_inl hsp, h7⟩, h5⟩
end PositivityTheory.ThKW.S
