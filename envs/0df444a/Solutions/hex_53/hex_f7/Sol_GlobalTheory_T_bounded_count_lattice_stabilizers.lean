-- Prove2me | solution 1 for GlobalTheory.T.bounded_count_lattice_stabilizers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:46.790429+00:00
-- url     : https://prove2.me/submissions/e9c0057e-30b7-43f4-8b06-7ce8e9a54e2f

import Mathlib
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizersStatement
import Theorems.hex_bf.hex_dc.Thm_GlobalTheory_StabClassCount_exists_card_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L],
    ∃ c : ℕ, ∀ m : ℕ, 0 < m → ∃ T : Finset (GAd σ J), T.card ≤ m ^ c ∧ ∀ g : GAd σ J,
      (∀ v, ∀ y ∈ latLoc F L v, m • ((matHom (Fv F v) σ J (proj σ J v g)).1 *ᵥ y) ∈ latLoc F L v ∧
        m • ((matHom (Fv F v) σ J (proj σ J v g)⁻¹).1 *ᵥ y) ∈ latLoc F L v) →
      ∃ x ∈ T, ∀ v, (proj σ J v x)⁻¹ * proj σ J v g ∈ stabLoc σ J L v := by
  first | exact @GlobalTheory.StabClassCount.exists_card_le | exact GlobalTheory.StabClassCount.exists_card_le | (intros; apply GlobalTheory.StabClassCount.exists_card_le <;> assumption)
end _root_.GlobalTheory.T
