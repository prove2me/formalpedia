-- Prove2me | solution 1 for ssc_d1_recursive_machine_trace
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:21.6013+00:00
-- url     : https://prove2.me/submissions/7d2b23fc-05f0-4e37-800c-246f897f4d48

import Definitions.hex_b1.hex_a5.Def_SscVisitGraph
import Definitions.hex_fe.hex_08.Def_SscContractTrace
import Theorems.hex_65.hex_f0.Thm_ssc_d1_driver_leaf_return

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode Ssc.StackCode.Workflow

set_option maxRecDepth 8000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work

theorem solution {q} (evalM : Machine q) (alu : BinaryMagnitude.Sound) :
    ∃D,∀ {d k C A b vdeg} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    Admissible C vdeg I → Evaluates evalM A b I entry → I.ell=k+1 →
    ∀cutoff points B,let ctx := packed (VisitGraph.ctx k cutoff points I w).fields
    let leaf := VisitGraph.native I entry w mon k B cutoff
    2≤B → (I.s+(encode I).length+2)^b≤B → ctx.length≤B →
    ∀first last n,DriverTrace.Trace (ContractTrace.Step alu ctx B leaf) first last n →
      ContractTrace.route first=some false → ContractTrace.route last=none →
    ∃t≤n*(B^D*2^(ReachableLeaf.vertexWidth C A I.s+cutoff)+1),(RecursiveDriver.machine alu evalM).Returns (B^D)
      (ContractTrace.bank alu ctx first) t (ContractTrace.bank alu ctx last) := by
  obtain ⟨e,native⟩ := ssc_d1_driver_leaf_return evalM
  obtain ⟨D,run⟩ := ContractTrace.run evalM alu e
  refine ⟨D,?_⟩
  intro d k C A b vdeg I entry w mon adm evaluates length_ cutoff points B ctx leaf big budget room first last n trace begin_ end_
  apply run ctx B _ leaf big room _ first last n trace begin_ end_
  intro raw value call
  obtain ⟨small,G,p,trail,limit,st,ans⟩ := call
  subst raw; subst value
  obtain ⟨u,price,work⟩ := native I entry evaluates w mon adm length_ G.graph G.refs (fun i=>(G.ready i).2.1) (fun i=>(G.ready i).2.2)
    cutoff points trail [true] B big budget room small (by simp; omega)
  have grow := Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left limit (ReachableLeaf.vertexWidth C A I.s))
  refine ⟨u,price.trans (Nat.mul_le_mul_left _ grow),?_⟩
  change (LeafBridge.machine evalM).Returns _ _ _ (OAI.Algorithms.SubexponentialSAT.ListRegisterProgram.wordStore
    (LeafBridge.bank ctx (LeafBridge.outState (LeafRequestTape.request (VisitGraph.directory G) (p+1) trail) (VisitGraph.answer G (p+1))) [false]))
  rw [LeafRequestTape.done_]
  exact work
