-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.pol_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:41:16.627799+00:00
-- url     : https://prove2.me/submissions/ee4ba79a-8f87-4312-befa-0b46cc083dfa

import Definitions.hex_42.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableBound
import Definitions.hex_7f.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EvensBeforePairwise
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Theorems.hex_83.hex_de.Thm_Formalism_MainNotions_Pf14_pol_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {r : ℕ} (M : Matrix (Fin r) (Fin r) (MvPolynomial (ι × Fin n) R)) (e : Fin r → ι → ℕ)
    (h : ∀ l b, M l b ∈ Pol R n (e l)) : M.det ∈ Pol R n (∑ l, e l) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h1 : ∏ i : Fin r, M (σ i) i ∈ Pol R n (∑ i : Fin r, e (σ i)) :=
    pol_prod Finset.univ _ _ fun i _ => h (σ i) i
  have h2 : (∑ i : Fin r, e (σ i)) = ∑ l, e l := Equiv.sum_comp σ e
  rw [h2] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact h1
  · rw [hs, Units.neg_smul, one_smul]; exact Submodule.neg_mem _ h1
end Formalism.MainNotions.Pf14
