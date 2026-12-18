-- Prove2me | solution 1 for GlobalTheory.Dieu.proj_comp_eq_of_comp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:10:54.676761+00:00
-- url     : https://prove2.me/submissions/ca8639ce-5dea-4779-b6fe-76073df888ca

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_f9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSurjectiveOfOmegaMapSurjectiveConnectedStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_85.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgHomSurjectiveIffFinrankKernelQuotientEqOneStatement
import Definitions.hex_5c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplittingStatement
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroupStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEtStatement
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIsogenyOmegaAndDualSurjective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
namespace GlobalTheory.Dieu
theorem _root_.solution {X X₀ X₁ Y : PDivGroup p k} (f : X ⟶ Y) (π₀ : X ⟶ X₀)
    (i₀ : X₀ ⟶ X) (π₁ : X ⟶ X₁) (i₁ : X₁ ⟶ X) (hX : π₀ ≫ i₀ + π₁ ≫ i₁ = 𝟙 X)
    (h : i₀ ≫ f = 0) : π₁ ≫ i₁ ≫ f = f := by
  have h' : π₀ ≫ i₀ ≫ f = 0 := by rw [h, Limits.comp_zero]
  calc π₁ ≫ i₁ ≫ f = π₀ ≫ i₀ ≫ f + π₁ ≫ i₁ ≫ f := by rw [h', zero_add]
    _ = 𝟙 X ≫ f := by rw [← hX, Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = f := Category.id_comp f
end GlobalTheory.Dieu
