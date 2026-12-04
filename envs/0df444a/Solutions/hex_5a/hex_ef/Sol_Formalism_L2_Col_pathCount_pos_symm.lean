-- Prove2me | solution 1 for Formalism.L2.Col.pathCount_pos_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:37:53.363593+00:00
-- url     : https://prove2.me/submissions/1db3ed7c-efa6-4d20-b22e-9ed3ec6f8129

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_4b.hex_08.Thm_Formalism_L2_Col_neighbour_path_transfer
import Theorems.hex_fb.hex_33.Thm_Formalism_L2_Col_mem_heckeNeighbour_iff
import Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN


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
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (hneQ : conjPrime₂ Q ≠ Q) (hQP : Q ≠ P) (hQP' : Q ≠ conjPrime₂ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) (i j : ℕ)
    (d f : DecoSet E n ST SG) (h : 0 < decorationPathCount P.asIdeal Q.asIdeal i j d f) :
    0 < decorationPathCount Q.asIdeal P.asIdeal j i d f := by
  classical
  unfold decorationPathCount at h ⊢
  obtain ⟨e, he⟩ := Finset.card_pos.1 h
  rw [Finset.mem_filter, mem_heckeNeighbour_iff, mem_heckeNeighbour_iff] at he
  obtain ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩ := he
  obtain ⟨N', hl, hu, hnb, hsame, hnb2⟩ := neighbour_path_transfer hneQ hQP hQP' d.2.lat d.2.uni f.2.uni a1 a2
  let e' : DecoSet E n ST SG := ⟨{ N := N', f := d.1.f, be := d.1.be },
    d.2.replN hl hu (fun R => hsame R.1 (hSTQ R).1 (hSTQ R).2) (fun w => hsame w.1 (hSGQ w).1 (hSGQ w).2)⟩
  refine Finset.card_pos.2 ⟨e', ?_⟩
  rw [Finset.mem_filter, mem_heckeNeighbour_iff, mem_heckeNeighbour_iff]
  exact ⟨⟨hnb, rfl, rfl⟩, hnb2, b2.trans b1, c2.trans c1⟩
end Formalism.L2.Col
