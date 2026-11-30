-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:05.365082+00:00
-- url     : https://prove2.me/submissions/0b16e80c-27ca-4c03-b01f-0af0db3538a2

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_5a.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LineDegreeBundleStatement
import Definitions.hex_ee.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms
import Theorems.hex_1b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_OneBlockStandard_proof_86583f6dbece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {e' r N : ℕ} (om : Module.Basis (Fin (e' + 1)) ℤ (𝓞 K))
    (e : Fin (e' + 1) × Fin (r + 1) ≃ Fin (N + 1)) :
    IsDualBasis (HermLattice.standard K (r + 1)).lattice (pairForms om e) := by
  obtain ⟨h, -, -⟩ := GroundTheory.Heights₂.Heights.OneBlockStandard.proof K e' r om
  let g : Fin (N + 1) ≃ Fin (oneBlockSize e' r + 1) := e.symm.trans (oneBlockIndex e' r).symm
  have hφ : pairForms om e = oneBlockForms om ∘ g := by
    funext b
    simp [pairForms, oneBlockForms, g]
  rw [hφ]
  exact ⟨h.independent.comp g g.injective, by rw [g.surjective.range_comp]; exact h.span_eq⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
