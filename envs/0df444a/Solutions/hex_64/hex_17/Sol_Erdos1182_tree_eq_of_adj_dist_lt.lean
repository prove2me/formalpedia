-- Prove2me | solution 1 for Erdos1182.tree_eq_of_adj_dist_lt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.61381+00:00
-- url     : https://prove2.me/submissions/1015569f-3f33-4e68-80d9-97748879fe57

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}
theorem solution (hT : T.IsTree) (r : V) {v w₁ w₂ : V} (h₁ : T.Adj v w₁)
    (h₂ : T.Adj v w₂) (hd₁ : T.dist r w₁ < T.dist r v) (hd₂ : T.dist r w₂ < T.dist r v) :
    w₁ = w₂ := by
  classical
  obtain ⟨pv, hpv, hlv⟩ := hT.connected.exists_path_of_dist r v
  have key : ∀ w, T.Adj v w → T.dist r w < T.dist r v → w = pv.penultimate := by
    intro w hw hd
    obtain ⟨pw, hpw, hlw⟩ := hT.connected.exists_path_of_dist r w
    have hvw : v ∉ pw.support := by
      intro hv
      have h1 := SimpleGraph.Walk.length_takeUntil_le_length pw hv
      have h2 := SimpleGraph.dist_le (pw.takeUntil v hv)
      lia
    have hw' := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpv hpw hw hvw
    exact hT.isAcyclic.eq_penultimate_of_adj_end hpv hw hw'
  rw [key w₁ h₁ hd₁, key w₂ h₂ hd₂]
