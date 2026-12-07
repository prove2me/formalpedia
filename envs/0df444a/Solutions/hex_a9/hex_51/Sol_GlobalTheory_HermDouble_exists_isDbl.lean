-- Prove2me | solution 1 for GlobalTheory.HermDouble.exists_isDbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:02.377322+00:00
-- url     : https://prove2.me/submissions/88cea1c4-5d27-4e59-9163-e85cb07856b6

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_a0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpace
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_HermDouble_isHermND_of_isHerm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_c6.hex_f4.Thm_GlobalTheory_DblIwasawa_isCompact_and_iwasawaOf
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.HermDouble
namespace GlobalTheory.HermDouble
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' →
    ∃ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ := by
  intro _ F E _ _ _ _ _ σ B hB n r s' X hX
  let X₂ : Spc F E (n + n) :=
    { J := dblGram finSumFinEquiv X.J
      L := sumLat finSumFinEquiv X.L X.L
      θ := fun w => blkMat finSumFinEquiv (X.θ w) (-X.θ w)
      bas := fun v => blkGL finSumFinEquiv (X.bas v, X.bas v) }
  have hK := GlobalTheory.StabHaar.isStab_stabK (σ := σ) B X₂
  refine ⟨X₂, GlobalTheory.DefDoubling.ioA σ X.J, GlobalTheory.StabHaar.stabK (σ := σ) B X₂, rfl, rfl, fun _ => rfl, fun _ _ => rfl, hK, ?_⟩
  exact (GlobalTheory.DblIwasawa.isCompact_and_iwasawaOf F E σ hB.cm hB.unram B n X (isHermND_of_isHerm hX) hX.lat hX.dual
    hX.cartan X₂ rfl rfl (fun _ => rfl) _ hK).2
end GlobalTheory.HermDouble
