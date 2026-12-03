-- Prove2me | solution 1 for Formalism.L2.Col.pathCount_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:32:32.385135+00:00
-- url     : https://prove2.me/submissions/c2f7e8c9-2baf-483b-beb2-b5ff22187ce3

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_bb.hex_1b.Thm_Formalism_L2_Col_neighbour_inf_eq_sup
import Theorems.hex_fb.hex_33.Thm_Formalism_L2_Col_mem_heckeNeighbour_iff
import Theorems.hex_27.hex_ec.Thm_Formalism_L2_Col_IsHeckeNbr_eq_glue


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
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (hne : conjPrime₂ P ≠ P) (hQP' : Q ≠ conjPrime₂ P)
    (hQbP : conjPrime₂ Q ≠ conjPrime₂ P) (i j : ℕ) (d f : DecoSet E n ST SG) : decorationPathCount P.asIdeal Q.asIdeal i j d f ≤ 1 := by
  classical
  unfold decorationPathCount
  rw [Finset.card_le_one]
  intro e₁ h₁ e₂ h₂
  rw [Finset.mem_filter, mem_heckeNeighbour_iff, mem_heckeNeighbour_iff] at h₁ h₂
  obtain ⟨⟨a1, b1, c1⟩, a1', -, -⟩ := h₁
  obtain ⟨⟨a2, b2, c2⟩, a2', -, -⟩ := h₂
  have g1 := IsHeckeNbr.eq_glue d.2.lat d.2.uni e₁.2.uni P hne a1
  have g2 := IsHeckeNbr.eq_glue d.2.lat d.2.uni e₂.2.uni P hne a2
  rw [neighbour_inf_eq_sup hQP' hQbP a1 a1'] at g1
  rw [neighbour_inf_eq_sup hQP' hQbP a2 a2'] at g2
  exact Subtype.ext (Deco.ext (g1.trans g2.symm) (b1.trans b2.symm) (c1.trans c2.symm))
end Formalism.L2.Col
