-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:50.680053+00:00
-- url     : https://prove2.me/submissions/c9efe1c9-fe3e-4a23-84a3-6c691dbfffc4

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution {μ : (Σ _ : Unit, Fin 2) →₀ ℕ} {n : ℕ} (h : μ ⟨(), 0⟩ + μ ⟨(), 1⟩ = n) (s : S) :
    IsMultiHomog (ι := L) (monomial μ s : MRingOver S L) (fun _ => n) := by
  intro m hm k
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  cases k
  show ∑ i : Fin 2, μ ⟨(), i⟩ = n
  rw [Fin.sum_univ_two]
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
