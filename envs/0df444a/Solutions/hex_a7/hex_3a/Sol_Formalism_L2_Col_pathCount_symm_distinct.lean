-- Prove2me | solution 1 for Formalism.L2.Col.pathCount_symm_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:48:46.743447+00:00
-- url     : https://prove2.me/submissions/4f8c6ab2-f051-4fac-afc6-a59644367ea8

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_1a.hex_f6.Thm_Formalism_L2_Col_conjPrime_ne_conjPrime
import Theorems.hex_4b.hex_75.Thm_Formalism_L2_Col_ne_conjPrime_symm
import Theorems.hex_96.hex_53.Thm_Formalism_L2_Col_pathCount_le_one
import Theorems.hex_5a.hex_ef.Thm_Formalism_L2_Col_pathCount_pos_symm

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
theorem _root_.solution (P Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hneQ : conjPrime₂ Q ≠ Q) (hQP : Q ≠ P)
    (hQP' : Q ≠ conjPrime₂ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) (i j : ℕ)
    (d f : DecoSet E n ST SG) : decorationPathCount P.asIdeal Q.asIdeal i j d f = decorationPathCount Q.asIdeal P.asIdeal j i d f := by
  have hPQ : P ≠ Q := Ne.symm hQP
  have hPQ' : P ≠ conjPrime₂ Q := ne_conjPrime_symm hQP'
  have h1 := pathCount_le_one hne hQP' (conjPrime_ne_conjPrime hQP) i j d f
  have h2 := pathCount_le_one hneQ hPQ' (conjPrime_ne_conjPrime hPQ) j i d f
  have i1 := pathCount_pos_symm hneQ hQP hQP' hSTQ hSGQ i j d f
  have i2 := pathCount_pos_symm (P := Q) (Q := P) hne hPQ hPQ' hST hSG j i d f
  by_cases hx : 0 < decorationPathCount P.asIdeal Q.asIdeal i j d f
  · have hy := i1 hx
    omega
  · have hy : ¬ 0 < decorationPathCount Q.asIdeal P.asIdeal j i d f := fun h => hx (i2 h)
    omega
end Formalism.L2.Col
