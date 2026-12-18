-- Prove2me | solution 1 for GlobalTheory.Dieu.comp_proj_eq_of_comp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:12:51.082916+00:00
-- url     : https://prove2.me/submissions/5f8c6bee-4b60-42d3-9fd1-50ed82490579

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
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id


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
theorem _root_.solution {X Y Y₀ Y₁ : PDivGroup p k} (f : X ⟶ Y) (r₀ : Y ⟶ Y₀)
    (j₀ : Y₀ ⟶ Y) (r₁ : Y ⟶ Y₁) (j₁ : Y₁ ⟶ Y) (hY : r₀ ≫ j₀ + r₁ ≫ j₁ = 𝟙 Y)
    (h : f ≫ r₁ = 0) : f ≫ r₀ ≫ j₀ = f := by
  have h' : f ≫ r₁ ≫ j₁ = 0 := by rw [← Category.assoc, h, Limits.zero_comp]
  calc f ≫ r₀ ≫ j₀ = f ≫ r₀ ≫ j₀ + f ≫ r₁ ≫ j₁ := by rw [h', add_zero]
    _ = f ≫ 𝟙 Y := by rw [← hY, Preadditive.comp_add]
    _ = f := Category.comp_id f
end GlobalTheory.Dieu
