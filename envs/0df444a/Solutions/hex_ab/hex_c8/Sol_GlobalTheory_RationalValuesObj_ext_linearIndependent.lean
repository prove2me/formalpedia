-- Prove2me | solution 1 for GlobalTheory.RationalValuesObj.ext_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:45.850761+00:00
-- url     : https://prove2.me/submissions/8d6856c7-2ff5-4b23-b8b4-c3a8470ece21

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_98.hex_1b.Thm_GlobalTheory_RationalValuesObj_apply_eq_sum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b1.hex_35.Thm_GlobalTheory_Proof_PlaceExtensionValues_exists_ext_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues (IsCoefExt RationalValues RationalValuesAt ValuesIn)
open GlobalTheory.Proof.PlaceExtensionValues
open GlobalTheory GlobalTheory.RationalValuesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ} {ι : K →+* K'}
  {I : Type} [Fintype I] {n : ℕ} {lam : I → DomWeight n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {c₀ : VV K lam →ₛₗ[σ] W} {c' c'' : VV K' lam →ₛₗ[σ'] W}
namespace GlobalTheory.RationalValuesObj
theorem _root_.solution (h : IsCoefExt ι lam c₀ c') (hli : LinearIndependent ℂ fun j => c₀ (bVV K lam j)) :
    LinearIndependent ℂ fun j => c' (bVV K' lam j) := by
  classical
  rw [linearIndependent_iff_card_le_finrank_span] at hli ⊢
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => c' (bVV K' lam j))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine hli.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  rintro _ ⟨j, rfl⟩
  obtain ⟨v', hv'⟩ := exists_ext_val h (bVV K lam j)
  show c₀ (bVV K lam j) ∈ Submodule.span ℂ (Set.range fun j => c' (bVV K' lam j))
  rw [← hv', apply_eq_sum c' v']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
end GlobalTheory.RationalValuesObj
