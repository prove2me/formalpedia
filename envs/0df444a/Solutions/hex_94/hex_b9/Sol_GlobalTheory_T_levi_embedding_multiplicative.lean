-- Prove2me | solution 1 for GlobalTheory.T.levi_embedding_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:00.829415+00:00
-- url     : https://prove2.me/submissions/2f395fb5-805c-42a2-a4b0-ea91a26d12a7

import Mathlib
import Definitions.hex_6d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicativeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_40.Thm_GlobalTheory_LeviSec_leviSection_props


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (r s r₁ s₁ i₀ i₁ : ℕ) (H : Plane E n n₁), B.IsGood σ → X.IsHerm σ B r s →
    X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ m : (AE F E)ˣ → UA σ X₁.J → UA σ X.J, (∀ l g₀, IsLevi H l g₀ (m l g₀)) →
    (∀ l l' g g', m (l * l') (g * g') = m l g * m l' g') ∧ Continuous (fun x : (AE F E)ˣ × UA σ X₁.J => m x.1 x.2) ∧
    (∀ l g, m l g ∈ GlobalTheory.IwLine.lineStab σ X.J H.x) ∧
    (∀ q ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∃! z : unip σ X H × ((AE F E)ˣ × UA σ X₁.J), q = z.1.1 * m z.2.1 z.2.2) ∧
    IsClosed (GlobalTheory.IwLine.lineStab σ X.J H.x : Set (UA σ X.J)) ∧ IsClosed (unip σ X H : Set (UA σ X.J)) ∧
    unip σ X H ≤ GlobalTheory.IwLine.lineStab σ X.J H.x ∧ ∀ q ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∀ u ∈ unip σ X H, q * u * q⁻¹ ∈ unip σ X H := by
  first | exact @GlobalTheory.LeviSec.leviSection_props | exact GlobalTheory.LeviSec.leviSection_props | (intros; apply GlobalTheory.LeviSec.leviSection_props <;> assumption)
end _root_.GlobalTheory.T
