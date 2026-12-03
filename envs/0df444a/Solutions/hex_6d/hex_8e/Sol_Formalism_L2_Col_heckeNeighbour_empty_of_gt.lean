-- Prove2me | solution 1 for Formalism.L2.Col.heckeNeighbour_empty_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:33:28.67858+00:00
-- url     : https://prove2.me/submissions/177ba8cb-8e92-4fb2-8765-abfc24d52c23

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_c6.hex_66.Thm_Formalism_L2_Col_DecoSet_card_heckeSet
import Theorems.hex_91.hex_93.Thm_Formalism_L2_Col_gaussBin_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P)
  (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
include hne hST hSG
omit hne hST hSG
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hneQ : conjPrime₂ Q ≠ Q) (hSTQ : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q)
    (hSGQ : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) {i : ℕ} (hi : n < i) (g : DecoSet E n ST SG) :
    g.heckeNb Q.asIdeal i = ∅ := by
  unfold DecoSet.heckeNb
  split_ifs with hfin
  · have hc := DecoSet.card_heckeSet g Q hneQ hSTQ hSGQ i
    rw [gaussBin_eq_zero _ hi] at hc
    haveI := hfin.to_subtype
    have hemp : g.heckeSet Q.asIdeal i = ∅ := by
      rcases Nat.card_eq_zero.mp hc with hc | hc
      · exact Set.isEmpty_coe_sort.mp hc
      · exact absurd hfin (Set.infinite_coe_iff.mp hc)
    exact Set.Finite.toFinset_eq_empty.mpr hemp
  · rfl
end Formalism.L2.Col
