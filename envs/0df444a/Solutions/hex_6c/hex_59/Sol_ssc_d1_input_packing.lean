-- Prove2me | solution 1 for ssc_d1_input_packing
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:11.777936+00:00
-- url     : https://prove2.me/submissions/907864f6-f2b3-4359-bf51-647bfdba161c

import Definitions.hex_f0.hex_22.Def_SscChildPorts
import Theorems.hex_ba.hex_82.Thm_ssc_d1_numeric_placement
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner


theorem solution (C polynomial : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ I : Ssc.D1.Input, s₀≤I.s → Ssc.D1.Admissible C polynomial I →
      let logSize := Nat.clog 2 I.s
      let a := Ssc.D1.packetLogSize logSize 0
      let H := 2*I.edges/((64^a*64^a)*2^a)+1
      let K := Fin H × Ssc.D1.Labels a 64
      Ssc.D1.leafThreshold I.s logSize < I.edges →
      ∃ (place : Fin I.edges → K × Fin (2^a)) (lv : Fin a → Fin I.left → Fin 64) (rv : Fin a → Fin I.right → Fin 64),
        Function.Injective place ∧
        (∀ (i : Fin a) v, ∀ e∈I.leftPort v, (Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)).1=lv i v) ∧
        (∀ (i : Fin a) v, ∀ e∈I.rightPort v, (Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)).2=rv i v) ∧
        Fintype.card K*2^a≤3*I.edges ∧ 2*2^a≤⌈(I.s:ℝ)^(9/10:ℝ)⌉₊ ∧
        ∀ (i : Fin a) g, let L : Ssc.D1.TileLayout K I.edges a 64 := ⟨place,fun k => k.2 i,i⟩
          8*L.edgeCount g≤I.edges := by
  obtain ⟨threshold,get⟩ := ssc_d1_numeric_placement C hC
  refine ⟨threshold,?_⟩
  intro I enough admiss
  obtain ⟨_,_,_,_,_,nEdges,_,leftPerm,rightPerm,degree⟩ := admiss
  let ends := fun e => (Ssc.D1.portOwner I.leftPort leftPerm e,Ssc.D1.portOwner I.rightPort rightPerm e)
  have left := ssc_d1_port_owner I.leftPort leftPerm
  have right := ssc_d1_port_owner I.rightPort rightPerm
  have lcap (v) : (Finset.univ.filter (fun j => (ends j).1=v)).card≤⌈(I.s:ℝ)^(9/10:ℝ)⌉₊ := (left.2 v).le.trans (degree (.inl v))
  have rcap (v) : (Finset.univ.filter (fun j => (ends j).2=v)).card≤⌈(I.s:ℝ)^(9/10:ℝ)⌉₊ := (right.2 v).le.trans (degree (.inr v))
  dsimp only
  intro active
  obtain ⟨place,inj,groups,budget,slots,children⟩ := get I.s 0 I.left I.right I.edges ends enough active (by simpa using nEdges) lcap rcap
  let a := Ssc.D1.packetLogSize (Nat.clog 2 I.s) 0
  let colors := Ssc.D1.greedyColoring ends (64^a) (by positivity)
  refine ⟨place,fun i v => finFunctionFinEquiv.symm (colors.1 v) i,fun i v => finFunctionFinEquiv.symm (colors.2 v) i,
    inj,?_,?_,budget,slots,children⟩
  · intro i v e he
    rw [groups]
    change finFunctionFinEquiv.symm (colors.1 (Ssc.D1.portOwner I.leftPort leftPerm e)) i=_
    rw [(left.1 v e).mpr he]
  · intro i v e he
    rw [groups]
    change finFunctionFinEquiv.symm (colors.2 (Ssc.D1.portOwner I.rightPort rightPerm e)) i=_
    rw [(right.1 v e).mpr he]
