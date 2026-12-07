-- Prove2me | solution 1 for GlobalTheory.LeviHC.der_comm_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:57.731702+00:00
-- url     : https://prove2.me/submissions/2dc02cbb-d2ca-454e-a2cc-e06bbc165e29

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationsCommuteDistinctPlaces
import Theorems.hex_11.hex_80.Thm_GlobalTheory_LeviHC_PlaceComm_der_comm_lines
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_b1.hex_87.Thm_GlobalTheory_LeviHC_exists_lines
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC
namespace GlobalTheory.LeviHC
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (w : InfinitePlace F) (τ : EmbOver E w) (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (SmG σ J)), IsDer σ J τ D →
    ∀ (w' : InfinitePlace F) (τ' : EmbOver E w') (D' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (SmG σ J)),
    IsDer σ J τ' D' → w ≠ w' → ∀ X X', D X * D' X' = D' X' * D X := by
  intro F E _ _ _ _ _ σ h n J hJ w τ D hD w' τ' D' hD' hw X X'
  obtain ⟨γ₁, γ₂, e1, e2, hX⟩ := exists_lines h hJ τ X
  obtain ⟨δ₁, δ₂, f1, f2, hX'⟩ := exists_lines h hJ τ' X'
  have c : ∀ {Z Z' : Matrix (Fin n) (Fin n) ℂ} {γ δ : ℝ → GAd σ J}, IsLineOf σ J τ Z γ → IsLineOf σ J τ' Z' δ →
      Commute (D Z) (D' Z') := fun hγ hδ => PlaceComm.der_comm_lines h hw hD hD' hγ hδ
  have key : Commute (D X) (D' X') := by
    rw [hX, hX']
    rw [map_add, map_add, LinearMap.map_smul D Complex.I _, LinearMap.map_smul D' Complex.I _]
    exact ((c e1 f1).add_right ((c e1 f2).smul_right Complex.I)).add_left
      (((c e2 f1).add_right ((c e2 f2).smul_right Complex.I)).smul_left Complex.I)
  exact key.eq
end GlobalTheory.LeviHC
