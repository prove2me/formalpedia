-- Prove2me | solution 1 for GlobalTheory.WeilL2Words.weilTransport_archimedeanSlice_sobolev_bounds_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:13.357729+00:00
-- url     : https://prove2.me/submissions/f4d853a0-065a-4a9f-8bd4-30008ab77b40

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_33.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimFinitePartsWeilOperatorsStatement
import Definitions.hex_2f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchDerivativeKeepsSumsFixedFinitePartsStatement
import Definitions.hex_33.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepDerivativeLawOfL2IsometricStatement
import Definitions.hex_cc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicDualBasisIntegralStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzL2WordBoundExistsStatement
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteL2ABoundWordsStatement
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ATransportGramTransposeStatement
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedArchHeisenbergDirectionsContinuousStatement
import Definitions.hex_5b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardArchimedeanAddCharOfStandardCharStatement
import Definitions.hex_51.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTransportArchimedeanSliceSobolevBounds
import Theorems.hex_cd.hex_4c.Thm_GlobalTheory_WeilL2Words_slice_l2_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_c4.hex_4b.Thm_GlobalTheory_T_exists_local_finiteDim_finiteParts_weilOperators
import Theorems.hex_ee.hex_b3.Thm_GlobalTheory_T_isStandardArchimedeanAddChar_of_standardChar
import Theorems.hex_79.hex_a8.Thm_GlobalTheory_T_l2A_transport_gram_transpose
import Theorems.hex_97.hex_f0.Thm_GlobalTheory_T_transportedWeil_preserves_schwartz_heisenberg_equivariant
import Theorems.hex_7b.hex_a9.Thm_GlobalTheory_T_transported_archHeisenbergDirections_continuous
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open MeasureTheory
namespace GlobalTheory.WeilL2Words
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (S T : HSp D) (χS χT : (AE D)ˣ →* Circle), IsHeckeChar D χS → IsHeckeChar D χT →
      ResEta D χS S.rank → ResEta D χT T.rank →
      ∀ (JA : Matrix (Fin T.rank) (Fin T.rank) D.host.E) (JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E)
        (ξ : AF D.host.F ⊗[D.host.F] D.host.E), JA = T.gramᵀ →
        ξ • incM D.host.F JB = incM D.host.F (D.host.xi0 • S.gram⁻¹) →
        ∀ (κ : Type) [Fintype κ]
          (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ (incM D.host.F JA) (incM D.host.F JB)) κ),
          (∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E, ∃ y z : κ → D.host.F,
            co.e (incM D.host.F x) = (fun i => algebraMap D.host.F (AF D.host.F) (y i), fun i => algebraMap D.host.F (AF D.host.F) (z i))) →
          ∀ ω : GA D S × GA D T →* Module.End ℂ (Formalism.IndefR.Datum.WO S T → ℂ),
            Formalism.IndefR.Datum.IsWeilDatumO ψ S T χS χT ω →
 ∀ om : GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F JA) ×
      GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F JB) →* Module.End ℂ ((κ → AF D.host.F) → ℂ),
                       GlobalTheory.WeilSchrodinger.IsTransport ψ co ω om →
  ∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F κ, ∀ (y : κ → FiniteAdeleRing (𝓞 D.host.F) D.host.F) p0 (i j : ℕ), ∃ B : ℝ,
      ∀ᶠ p in nhds p0, ∫ x, (‖x‖ ^ i * ‖iteratedFDeriv ℝ j (fun x => om p Φ (GlobalTheory.WeilCont.adeleJoin D.host.F x y)) x‖) ^ 2 ≤ B := by
  intro D ψ hψ S T χS χT hS hT hrS hrT JA JB ξ hA hJB κ _ co hco ω hω om hom Φ hΦ y p0 i j
  have hI := GlobalTheory.T.transportedWeil_preserves_schwartz_heisenberg_equivariant D ψ hψ S T χS χT hS hT hrS hrT JA JB ξ hA hJB κ co hco ω hω om hom
  obtain ⟨M, himpl, hM⟩ := GlobalTheory.T.transported_archHeisenbergDirections_continuous D ψ _ _ JA JB ξ κ co om hI.2
  obtain ⟨μ, hμ, hiso⟩ := GlobalTheory.T.l2A_transport_gram_transpose D ψ hψ S T χS χT hS hT hrS hrT JA JB ξ hA hJB κ co hco ω hω om hom
  exact GlobalTheory.WeilL2Words.slice_l2_of (GlobalTheory.T.isStandardArchimedeanAddChar_of_standardChar D ψ hψ) om hI.1 M himpl hM μ hμ hiso hΦ p0
    (GlobalTheory.T.exists_local_finiteDim_finiteParts_weilOperators D ψ hψ S T χS χT hS hT hrS hrT JA JB ξ hA hJB κ co hco ω hω om hom Φ hΦ p0) y i j
end GlobalTheory.WeilL2Words
