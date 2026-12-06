-- Prove2me | solution 1 for ssc_circuit_entry_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:37.294404+00:00
-- url     : https://prove2.me/submissions/25483a37-c935-49a7-aa12-2817b6a76c26

import Definitions.hex_da.hex_f8.Def_SscNetworkReader
import Theorems.hex_28.hex_c6.Thm_ssc_d1_entry_query_parser
import Theorems.hex_d4.hex_d1.Thm_ssc_circuit_entry_parse
open Ssc Ssc.D1 Ssc.PortReadFacts

theorem solution {l r e : ℕ} (s p : ℕ) (G : Ssc.Network l r e) (v : Ssc.D1.Vertex (Ssc.D1.booleanLift s p G))
    (args : List Bool) (arity : args.length=(Ssc.D1.ports (Ssc.D1.booleanLift s p G) v).length) (hp : 0<p) :
    Ssc.D1.Reader.booleanVertex (Ssc.D1.query (Ssc.D1.booleanLift s p G) v args)=
      some (Ssc.D1.record (Ssc.D1.booleanLift s p G) (Ssc.D1.booleanEntry s p G v args)) := by
  let I := booleanLift s p G
  have q := ssc_d1_entry_query_parser I v args [] arity
  simp only [List.append_nil] at q
  have dsc : Sum.elim I.leftDescription I.rightDescription v=
      (Sum.elim G.left G.right v).encode.flatMap symbolBits := by cases v <;> rfl
  obtain ⟨sym,en⟩ := ssc_circuit_entry_parse (Sum.elim G.left G.right v) []
  rw [List.append_nil] at en
  have cap : 1<2^p := Nat.one_lt_pow (by omega) (by decide)
  change Reader.booleanVertex (query I v args)=_
  simp [Reader.booleanVertex,q,dsc,sym,en]
  change (List.finRange p).map (fun b : Fin p => ((if (Sum.elim G.left G.right v).eval args then 1 else 0 : ℕ)).testBit b.val)=_
  have one : ((1:Polynomial (ZMod (2^p))).coeff 0).val=1 := by
    rw [Polynomial.coeff_one_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt cap]
  cases yes : (Sum.elim G.left G.right v).eval args <;>
    simp [yes,record,booleanEntry,booleanLift,show List.finRange 1=[0] by rfl]
  · change List.replicate p false=(List.finRange p).map (fun b : Fin p => ((0:Polynomial (ZMod (2^p))).coeff 0).val.testBit b.val)
    simp
  · change ∀ b : Fin p, (1:ℕ).testBit b.val=((1:Polynomial (ZMod (2^p))).coeff 0).val.testBit b.val
    rw [one]
    exact fun _=>rfl
