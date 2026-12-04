-- Prove2me | solution 1 for Formalism.L2.Col.neighbour_of_topNeighbour_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:40.02418+00:00
-- url     : https://prove2.me/submissions/2f1ab397-9096-4fde-97f5-e7f4f86bac0e

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_5e.hex_28.Thm_Formalism_L2_Col_neighbour_conj_of_topNeighbour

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
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ Q ≠ Q) {g z h : DecoSet E n ST SG} {j : ℕ} (hj : j ≤ n)
    (hz : z ∈ g.heckeSet Q.asIdeal n) (hh : h ∈ g.heckeSet Q.asIdeal j) : h ∈ z.heckeSet (conjPrime₂ Q).asIdeal (n - j) := by
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨hh1, hh2, hh3⟩ := hh
  exact ⟨neighbour_conj_of_topNeighbour Q hne hj g.2.lat z.2.lat h.2.lat g.2.uni z.2.uni h.2.uni hz1 hh1, hh2.trans hz2.symm,
    hh3.trans hz3.symm⟩
end Formalism.L2.Col
