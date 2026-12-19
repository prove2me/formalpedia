-- Prove2me | solution 1 for P06_EncodingRunCostExact
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:04:23.967081+00:00
-- url     : https://prove2.me/submissions/50360e7e-1541-49d0-a1f0-68957233a411

import Definitions.hex_54.hex_18.Def_P06_EncodingRunCost
import Theorems.hex_4e.hex_5e.Thm_P06_ExplicitThreeSignatureGraphEncoding

namespace EncodingRunCost
open ExplicitThreeSignature
variable {n : ℕ}

theorem vertex_run (vs : List (Vertex n)) :
    scan emitVertex vs = ⟨vs.map wide, 12 * vs.length + 2⟩ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [scan, ih, Run.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [inspect, emitVertex, cons, literal, pair, atom, nil, List.length_cons]
    omega

theorem edge_run (es : List (Edge n)) :
    scan emitEdge es = ⟨core es, 20 * es.length + 2⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨v,w⟩
    rw [scan, ih, Run.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [inspect, emitEdge, cons, literal, pair, atom, List.length_cons]
    omega

theorem rows_sat (vs : List (Vertex n)) (es : List (Edge n))
    (cover : ∀ v : Vertex n, v ∈ vs) :
    Satisfiable (core es, vs.map wide) ↔ TwoSignatureReduction.WideFormulaSat (core es) wide := by
  constructor
  · rintro ⟨x,hc,hw⟩
    exact ⟨x,hc,fun v => hw (wide v) (List.mem_map.mpr ⟨v,cover v,rfl⟩)⟩
  · rintro ⟨x,hc,hw⟩
    refine ⟨x,hc,?_⟩
    intro row hm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact hw v

end EncodingRunCost

open EncodingRunCost

theorem solution : EncodingRunCost.Statement := by
  intro n vs es
  have output : (generate vs es).value = (ExplicitThreeSignature.core es,
      vs.map ExplicitThreeSignature.wide) := by
    rw [generate, edge_run, vertex_run]
    rfl
  have cost : (generate vs es).work = 12 * vs.length + 20 * es.length + 5 := by
    rw [generate, edge_run, vertex_run]
    simp only [pair]
    omega
  refine ⟨output, cost, by omega, ?_⟩
  intro cover loopless
  rw [output, rows_sat vs es cover]
  exact (P06_ExplicitThreeSignatureGraphEncoding n es loopless).2.2.2.1

#print axioms solution
