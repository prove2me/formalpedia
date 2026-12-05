-- Prove2me | solution 1 for ErdosHajnal.prime_six_leaffree
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T01:49:11.022031+00:00
-- url     : https://prove2.me/submissions/c10ef5ed-6964-43a7-ada0-d2a93f9ffa96
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
import Definitions.hex_f6.hex_41.Def_ErdosHajnal_SixGraphs
import Theorems.hex_ec.hex_e7.Thm_ErdosHajnal_prime_six_leaffree_classification
import Theorems.hex_3d.hex_c1.Thm_ErdosHajnal_eh_six_c6
import Theorems.hex_ed.hex_df.Thm_ErdosHajnal_eh_six_c6_chord
import Theorems.hex_92.hex_11.Thm_ErdosHajnal_eh_six_c5_apex
import Theorems.hex_a5.hex_d9.Thm_ErdosHajnal_eh_six_c6_chord_compl
import Theorems.hex_e9.hex_b2.Thm_ErdosHajnal_eh_six_c5_apex_compl
import Theorems.hex_c5.hex_33.Thm_ErdosHajnal_eh_six_prism

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- The Erdős–Hajnal property passes to a graph isomorphic to a graph with the
property. -/
lemma eh_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    ErdosHajnalConjectureFor G → ErdosHajnalConjectureFor H := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro X _ K hK
  have hKG : ¬ G ⊴ K := fun hGK => hK (e.isIndContained'.trans hGK)
  exact h K hKG

end ErdosHajnal

open ErdosHajnal

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsPrimeGraph G) (h6 : Fintype.card V = 6)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ErdosHajnalConjectureFor G := by
  classical
  obtain ⟨i, ⟨e⟩⟩ := prime_six_leaffree_classification G h6 h hl hlc
  fin_cases i
  · exact eh_of_iso e.symm eh_six_c6
  · exact eh_of_iso e.symm eh_six_c6_chord
  · exact eh_of_iso e.symm eh_six_c5_apex
  · exact eh_of_iso e.symm eh_six_c6_chord_compl
  · exact eh_of_iso e.symm eh_six_c5_apex_compl
  · exact eh_of_iso e.symm eh_six_prism
