-- Prove2me | solution 1 for Formalism.L2.Col.heckeSet_conj_eq_topNeighbour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:34.326589+00:00
-- url     : https://prove2.me/submissions/49e3caa1-a83c-4c07-b783-c7852df377ff

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_0e.hex_ed.Thm_Formalism_L2_Col_mem_heckeSet_iff_symm
import Theorems.hex_df.hex_3e.Thm_Formalism_L2_Col_topNeighbour_mem
import Theorems.hex_45.hex_91.Thm_Formalism_L2_Col_neighbour_of_topNeighbour_sub
import Theorems.hex_89.hex_dd.Thm_Formalism_L2_Col_conj_split_hypotheses
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime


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
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} (hj : j ≤ n) (g : DecoSet E n ST SG) :
    g.heckeSet (conjPrime₂ P).asIdeal j = (decoratedNeighbourAtPrime (conjPrime₂ P) g).heckeSet P.asIdeal (n - j) := by
  obtain ⟨h1, h2, h3⟩ := conj_split_hypotheses P hne hST hSG
  have hz := topNeighbour_mem (conjPrime₂ P) h1 h2 h3 g
  ext h
  constructor
  · intro hh
    have := neighbour_of_topNeighbour_sub (conjPrime₂ P) h1 hj hz hh
    rwa [conjugatePrime_conjugatePrime] at this
  · intro hh
    have hg : g ∈ (decoratedNeighbourAtPrime (conjPrime₂ P) g).heckeSet P.asIdeal n := by
      have := (mem_heckeSet_iff_symm (conjPrime₂ P) g (decoratedNeighbourAtPrime (conjPrime₂ P) g)).mp hz
      rwa [conjugatePrime_conjugatePrime] at this
    have := neighbour_of_topNeighbour_sub P hne (Nat.sub_le n j) hg hh
    rwa [Nat.sub_sub_self hj] at this
end Formalism.L2.Col
