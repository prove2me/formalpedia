-- Prove2me | solution 1 for ErdosHajnal.prime_atLeastSeven_leaffree
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T11:38:40.336052+00:00
-- url     : https://prove2.me/submissions/b99b9605-1782-44b6-ba69-a57460e12cf6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
import Definitions.hex_36.hex_9c.Def_ErdosHajnal_WeakViral
import Theorems.hex_78.hex_5c.Thm_ErdosHajnal_eh_of_viral
import Theorems.hex_eb.hex_e8.Thm_ErdosHajnal_prime_leaf_free_weak_viral
import Theorems.hex_b5.hex_9e.Thm_ErdosHajnal_weak_viral_viral

set_option autoImplicit false

open SimpleGraph

/-- The leaf-free core of the prime Erdős–Hajnal problem, obtained from the
weakly viral formulation of the core (Nguyen–Scott–Seymour, *Induced subgraph
density IV*, weak virality) together with the equivalence between weak virality
and virality (Lemma 4.1 of the same paper) and the implication from virality to
the Erdős–Hajnal property (`ErdosHajnal.eh_of_viral`). -/
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ErdosHajnal.IsPrimeGraph G) (h7 : 7 ≤ Fintype.card V)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ErdosHajnalConjectureFor G :=
  ErdosHajnal.eh_of_viral G
    (ErdosHajnal.weak_viral_viral G
      (ErdosHajnal.prime_leaf_free_weak_viral G h h7 hl hlc))
