-- Prove2me | solution 1 for ssc_d1_numeric_placement
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:43.111453+00:00
-- url     : https://prove2.me/submissions/0782db80-7b29-41eb-8896-4cb8e91fec13

import Definitions.hex_79.hex_68.Def_SscTiles
import Theorems.hex_18.hex_05.Thm_ssc_d1_packed_call
import Theorems.hex_ef.hex_79.Thm_ssc_d1_slot_tile_groups


theorem solution (C : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (s d l r M : ℕ) (ends : Fin M → Fin l × Fin r), s₀≤s →
      let logSize := Nat.clog 2 s
      let a := Ssc.D1.packetLogSize logSize d
      let Δ := ⌈(s:ℝ)^(9/10:ℝ)⌉₊
      let H := 2*M/((64^a*64^a)*2^a)+1
      let K := Fin H × Ssc.D1.Labels a 64
      let color := Ssc.D1.greedyColoring ends (64^a) (by positivity)
      Ssc.D1.leafThreshold s logSize < M → M*8^d≤C*s →
      (∀ v, (Finset.univ.filter (fun i => (ends i).1=v)).card ≤ Δ) →
      (∀ v, (Finset.univ.filter (fun i => (ends i).2=v)).card ≤ Δ) →
      ∃ place : Fin M → K × Fin (2^a), Function.Injective place ∧
        (∀ (i : Fin a) e, Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e) =
          (finFunctionFinEquiv.symm (color.1 (ends e).1) i,finFunctionFinEquiv.symm (color.2 (ends e).2) i)) ∧
        Fintype.card K*2^a≤3*M ∧ 2*2^a≤Δ ∧
        ∀ (i : Fin a) g, let groups := fun e => Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)
          8*((Ssc.D1.portsIn (fun e => (groups e).1) g).card+(Ssc.D1.portsIn (fun e => (groups e).2) g).card)≤M := by
  obtain ⟨threshold,pack⟩ := ssc_d1_packed_call C hC
  refine ⟨threshold,?_⟩
  intro s d l r M ends hs
  let a := Ssc.D1.packetLogSize (Nat.clog 2 s) d
  let H := 2*M/((64^a*64^a)*2^a)+1
  let K := Fin H × Ssc.D1.Labels a 64
  dsimp only
  intro active shrink ld rd
  obtain ⟨raw,inj,decode,budget,degree,parts⟩ := pack s d l r M ends hs active shrink ld rd
  let address := (Equiv.refl K).prodCongr (Ssc.D1.slotDigits (a:=a)).symm
  let place := fun e => address (raw e)
  have owners (i : Fin a) (e : Fin M) :
      Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)=Ssc.D1.packingLabels ends a 64 (by decide) e i := by
    rw [(ssc_d1_slot_tile_groups place (fun k : K => k.2 i) i e).2.1]
    have bit : Ssc.D1.slotDigits (place e).2 i=(raw e).2 i :=
      congrFun (Ssc.D1.slotDigits.apply_symm_apply (raw e).2) i
    rw [bit,show (place e).1=(raw e).1 from rfl]
    have h := decode e i
    cases eq : (raw e).2 i <;> simpa [eq] using h.symm
  refine ⟨place,address.injective.comp inj,owners,budget,degree,?_⟩
  intro i g
  exact (congrArg (fun G : Fin M → Fin 64 × Fin 64 =>
    8*((Ssc.D1.portsIn (fun e => (G e).1) g).card+(Ssc.D1.portsIn (fun e => (G e).2) g).card)≤M)
    (funext (owners i))).mpr (parts i g)
