-- Prove2me | solution 1 for GlobalTheory.T.compact_open_lattice_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:47.586204+00:00
-- url     : https://prove2.me/submissions/04096b8e-d670-4768-bf48-60445131e116

import Mathlib
import Definitions.hex_cd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLatticeImage
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_13.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLatticeImageStatement
import Theorems.hex_94.hex_06.Thm_GlobalTheory_HeisUniqLoc_eigen_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (v : Pl F) {κ G : Type} [Fintype κ] [AddCommGroup G]
    (ψ₀ : AddChar (Fv F v) ℂ), Continuous ψ₀ → ψ₀ ≠ 1 →
    ∀ (ℓ : G →+ (κ → Fv F v) × (κ → Fv F v)) (Γ : AddSubgroup G),
      IsOpen ((Γ.map ℓ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) : Set ((κ → Fv F v) × (κ → Fv F v))) →
      IsCompact ((Γ.map ℓ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) : Set ((κ → Fv F v) × (κ → Fv F v))) →
      (∀ w : (κ → Fv F v) × (κ → Fv F v), (∀ γ ∈ Γ, ψ₀ ((ℓ γ).1 ⬝ᵥ w.2 - w.1 ⬝ᵥ (ℓ γ).2) = 1) → w ∈ Γ.map ℓ) →
      ∀ (χ : G → ℂ) (φ φ' : (κ → Fv F v) → ℂ), φ ≠ 0 →
        (∀ γ ∈ Γ, schr ψ₀ (ℓ γ) φ = χ γ • φ) → (∀ γ ∈ Γ, schr ψ₀ (ℓ γ) φ' = χ γ • φ') → ∃ c : ℂ, φ' = c • φ := by
  first | exact @GlobalTheory.HeisUniqLoc.eigen_unique | exact GlobalTheory.HeisUniqLoc.eigen_unique | (intros; apply GlobalTheory.HeisUniqLoc.eigen_unique <;> assumption)
end _root_.GlobalTheory.T
