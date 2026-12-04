-- Prove2me | solution 1 for Formalism.L2.Col.mem_heckeSet_iff_topNeighbour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:27.837243+00:00
-- url     : https://prove2.me/submissions/7ddf5a72-8300-4216-b2f9-bd5c522f6500

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_0e.hex_ed.Thm_Formalism_L2_Col_mem_heckeSet_iff_symm
import Theorems.hex_df.hex_3e.Thm_Formalism_L2_Col_topNeighbour_mem
import Theorems.hex_d3.hex_b8.Thm_Formalism_L2_Col_topNeighbour_unique
import Theorems.hex_89.hex_dd.Thm_Formalism_L2_Col_conj_split_hypotheses
import Theorems.hex_7c.hex_78.Thm_Formalism_L2_Col_heckeSet_conj_eq_topNeighbour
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
theorem _root_.solution {i : ℕ} (hi : i ≤ n) (d e : DecoSet E n ST SG) :
    e ∈ d.heckeSet P.asIdeal i ↔ decoratedNeighbourAtPrime (conjPrime₂ P) e ∈ (decoratedNeighbourAtPrime (conjPrime₂ P) d).heckeSet P.asIdeal i := by
  obtain ⟨h1, h2, h3⟩ := conj_split_hypotheses P hne hST hSG
  have hZZ : ∀ g : DecoSet E n ST SG, decoratedNeighbourAtPrime P (decoratedNeighbourAtPrime (conjPrime₂ P) g) = g := by
    intro g
    have hz := topNeighbour_mem (conjPrime₂ P) h1 h2 h3 g
    have hg := (mem_heckeSet_iff_symm (conjPrime₂ P) g (decoratedNeighbourAtPrime (conjPrime₂ P) g)).mp hz
    rw [conjugatePrime_conjugatePrime] at hg
    exact (topNeighbour_unique P hne hST hSG hg).symm
  have hB := heckeSet_conj_eq_topNeighbour P hne hST hSG (Nat.sub_le n i) d
  rw [Nat.sub_sub_self hi] at hB
  have hB' := heckeSet_conj_eq_topNeighbour (conjPrime₂ P) h1 h2 h3 (Nat.sub_le n i) (decoratedNeighbourAtPrime (conjPrime₂ P) e)
  rw [conjugatePrime_conjugatePrime, Nat.sub_sub_self hi, hZZ] at hB'
  rw [← hB, mem_heckeSet_iff_symm (conjPrime₂ P) d (decoratedNeighbourAtPrime (conjPrime₂ P) e), conjugatePrime_conjugatePrime, hB',
    ← mem_heckeSet_iff_symm P d e]
end Formalism.L2.Col
