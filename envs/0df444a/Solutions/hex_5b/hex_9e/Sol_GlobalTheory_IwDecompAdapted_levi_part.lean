-- Prove2me | solution 1 for GlobalTheory.IwDecompAdapted.levi_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:34:51.652054+00:00
-- url     : https://prove2.me/submissions/6a8d5ab8-377e-42e8-8f32-521846e9b213

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalActionStatement
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalUniqueStatement
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviStabilizerUnipotentIntegral
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_fe.hex_f8.Thm_GlobalTheory_T_line_stabilizer_orthogonal_action
import Theorems.hex_7d.hex_2f.Thm_GlobalTheory_T_line_stabilizer_orthogonal_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IwDecompAdapted
namespace GlobalTheory.IwDecompAdapted
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ p ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∃ g₀ : UA σ X₁.J, ∀ z : Fin n₁ → AE F E, ∃ a : AE F E, mat p *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (mat g₀ *ᵥ z) + a • incV F H.x := by
  intro F E _ _ _ _ _ σ B n n₁ X Y X₁ H r s i₀ i₁ hB hX hH p hp
  obtain ⟨G, hG⟩ := GlobalTheory.T.line_stabilizer_orthogonal_action F E σ B n n₁ X Y X₁ H r s i₀ i₁ hB hX hH p hp
  obtain ⟨G', hG'⟩ := GlobalTheory.T.line_stabilizer_orthogonal_action F E σ B n n₁ X Y X₁ H r s i₀ i₁ hB hX hH p⁻¹ (Subgroup.inv_mem _ hp)
  obtain ⟨g₀, hg₀⟩ := GlobalTheory.T.line_stabilizer_orthogonal_unique F E σ B n n₁ X Y X₁ H r s i₀ i₁ hB hX hH p hp G G' hG hG'
  exact ⟨g₀, hg₀ ▸ hG⟩
end GlobalTheory.IwDecompAdapted
