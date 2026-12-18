-- Prove2me | solution 1 for AdvFaultPCP.claim_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:16:12.535338+00:00
-- url     : https://prove2.me/submissions/4c335420-c750-4305-9358-36e839a0c98b

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdvFaultPCP

namespace AdvFaultPCP.C64

variable {L : Type}

lemma mem_locs (c : GCirc L) (j t : ℕ) : (j, t) ∈ c.locs ↔ t ≤ c.T ∧ j ∈ c.act t := by
  simp only [GCirc.locs, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_sort,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', j', hj', rfl, rfl⟩
    exact ⟨by omega, hj'⟩
  · rintro ⟨ht, hj⟩
    exact ⟨t, by omega, j, hj, rfl, rfl⟩

lemma val_locIdx (c : GCirc (StdLabel (ZMod 2))) (det : ℕ → Finset ℕ) (lam : ℝ) (τ : ℕ × ℕ → ZMod 2)
    (p : ℕ × ℕ) (hp : p ∈ c.locs) :
    (cspOfGadget c det lam).val (fun i => τ (c.locs.get i)) (c.locIdx p) = τ p := by
  have hlt : c.locs.idxOf p < c.locs.length := List.idxOf_lt_length_of_mem hp
  unfold CSP.val
  rw [dif_pos (show c.locIdx p < (cspOfGadget c det lam).nvars from hlt)]
  simp only [GCirc.locIdx, List.get_eq_getElem]
  exact congrArg τ (List.getElem_idxOf hlt)

lemma find_unique (apps : List (GApp L)) (hnd : (apps.flatMap GApp.outs).Nodup)
    (a : GApp L) (ha : a ∈ apps) (j : ℕ) (hj : j ∈ a.outs) :
    apps.find? (fun b => decide (j ∈ b.outs)) = some a := by
  obtain ⟨b, hb⟩ : ∃ b, apps.find? (fun b => decide (j ∈ b.outs)) = some b := by
    rcases h : apps.find? (fun b => decide (j ∈ b.outs)) with _ | b
    · rw [List.find?_eq_none] at h
      exact absurd (h a ha) (by simpa using hj)
    · exact ⟨b, h⟩
  have hbmem := List.mem_of_find?_eq_some hb
  have hbj : j ∈ b.outs := by simpa using List.find?_some hb
  rw [hb]
  by_contra hne
  have hne' : b ≠ a := fun h => hne (by rw [h])
  rw [List.nodup_flatMap] at hnd
  have : Std.Symm (Function.onFun List.Disjoint (GApp.outs (L := L))) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have := hnd.2.forall hbmem ha hne'
  exact this hbj hj


abbrev G2 := StdLabel.gate (F := ZMod 2)

lemma run_succ (c : GCirc (StdLabel (ZMod 2))) (y : ℕ → ZMod 2) (t j : ℕ)
    (hj : j ∈ c.act (t + 1)) :
    (c.toCircuit G2).run y (t + 1) j =
      GCirc.layerFun G2 (c.layerAt t) ((c.toCircuit G2).run y t) j := by
  have hj' : j ∈ (c.toCircuit G2).act (t + 1) := hj
  simp only [Circuit.run, Circuit.runF, Circuit.mask, Circuit.noFault, if_pos hj']
  rfl

lemma layer_val (c : GCirc (StdLabel (ZMod 2))) (hc : c.WF G2) (t : ℕ) (ht : t < c.T)
    (a : GApp (StdLabel (ZMod 2))) (ha : a ∈ c.layerAt t) (s : ℕ → ZMod 2) (k : ℕ)
    (hk : k < a.outs.length) :
    GCirc.layerFun G2 (c.layerAt t) s a.outs[k] =
      (G2 a.lbl).f (fun i => s (a.ins.getD i 0))
        ⟨k, by rw [← (hc.2 t ht).1 a ha |>.2.1]; exact hk⟩ := by
  obtain ⟨hlen, hnd⟩ := (hc.2 t ht).1 a ha, (hc.2 t ht).2.2.2
  have hfind := find_unique (c.layerAt t) hnd a ha a.outs[k] (List.getElem_mem hk)
  have hnda : a.outs.Nodup := (List.nodup_flatMap.mp hnd).1 a ha
  have hidx : a.outs.idxOf a.outs[k] = k := List.Nodup.idxOf_getElem hnda k hk
  unfold GCirc.layerFun
  rw [hfind]
  simp only
  rw [dif_pos (by rw [hidx, ← hlen.2.1]; exact hk)]
  congr 1
  exact Fin.ext hidx


lemma fault_ok (c : GCirc (StdLabel (ZMod 2))) (hc : c.WF G2) (det : ℕ → Finset ℕ) (lam : ℝ)
    (y : ℕ → ZMod 2) (t : ℕ) (ht : t < c.T) (a : GApp (StdLabel (ZMod 2)))
    (ha : a ∈ c.layerAt t) :
    (cspOfGadget c det lam).SatBy
      (fun i => (fun p : ℕ × ℕ => (c.toCircuit G2).run y p.2 p.1) (c.locs.get i))
      (c.faultCons G2 t a) := by
  set τ : ℕ × ℕ → ZMod 2 := fun p => (c.toCircuit G2).run y p.2 p.1 with hτ
  obtain ⟨hlen_in, hlen_out, -⟩ := (hc.2 t ht).1 a ha
  have hins_act : ∀ j ∈ a.ins, j ∈ c.act t := by
    intro j hj
    rw [← (hc.2 t ht).2.2.1]
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨a, ha, hj⟩
  have houts_act : ∀ j ∈ a.outs, j ∈ c.act (t + 1) := by
    intro j hj
    show j ∈ ((c.layerAt t).flatMap GApp.outs).toFinset
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨a, ha, hj⟩
  have hvars : (c.faultCons G2 t a).vars.map
      ((cspOfGadget c det lam).val (fun i => τ (c.locs.get i))) =
      a.ins.map (fun j => τ (j, t)) ++ a.outs.map (fun j => τ (j, t + 1)) := by
    simp only [GCirc.faultCons, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      exact val_locIdx c det lam τ (j, t) ((mem_locs c j t).mpr ⟨ht.le, hins_act j hj⟩)
    · refine List.map_congr_left fun j hj => ?_
      exact val_locIdx c det lam τ (j, t + 1) ((mem_locs c j (t + 1)).mpr ⟨ht, houts_act j hj⟩)
  unfold CSP.SatBy
  rw [hvars]
  simp only [GCirc.faultCons]
  rw [if_pos]
  have hdrop : List.drop a.ins.length
      (a.ins.map (fun j => τ (j, t)) ++ a.outs.map (fun j => τ (j, t + 1))) =
      a.outs.map (fun j => τ (j, t + 1)) := List.drop_left' (by simp)
  have hargs : (fun i : Fin (G2 a.lbl).nIn =>
      (a.ins.map (fun j => τ (j, t)) ++ a.outs.map (fun j => τ (j, t + 1))).getD (↑i) 0) =
      (fun i : Fin (G2 a.lbl).nIn => (c.toCircuit G2).run y t (a.ins.getD i 0)) := by
    funext i
    have hi : (i : ℕ) < a.ins.length := by rw [hlen_in]; exact i.2
    have hi' : (i : ℕ) < (a.ins.map (fun j => τ (j, t))).length := by simpa using hi
    rw [List.getD_append _ _ _ _ hi', List.getD_eq_getElem _ _ hi', List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  rw [hdrop, hargs]
  apply List.ext_getElem
  · simp [hlen_out]
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hk : k < a.outs.length := by simpa using hk1
    show (c.toCircuit G2).run y (t + 1) a.outs[k] = _
    rw [run_succ c y t _ (houts_act _ (List.getElem_mem hk)), layer_val c hc t ht a ha _ k hk]


lemma zero_ok (c : GCirc (StdLabel (ZMod 2))) (det : ℕ → Finset ℕ) (lam : ℝ)
    (τ : ℕ × ℕ → ZMod 2) (p : ℕ × ℕ) (hp : p ∈ c.locs) (h0 : τ p = 0) :
    (cspOfGadget c det lam).SatBy (fun i => τ (c.locs.get i)) (c.zeroCons p) := by
  unfold CSP.SatBy
  simp only [GCirc.zeroCons, List.map_cons, List.map_nil, List.headD_cons]
  rw [val_locIdx c det lam τ p hp, h0]

end AdvFaultPCP.C64

open AdvFaultPCP.C64

theorem solution (ι : Type) [Fintype ι] (gate : ι → Gate (ZMod 2)) (R : GCirc (Option ι))
    (Rb : GCirc (StdLabel (ZMod 2))) (hRb : Rb.WF StdLabel.gate)
    (h63 : (∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) →
      ∃ z, (Rb.toCircuit (StdLabel.gate (F := ZMod 2))).OutputsConst z 0)
    (R' : GCirc (StdLabel (ZMod 2))) (hR' : R'.WF StdLabel.gate) {nin nout : ℕ}
    (ein : Fin nin → ℕ) (eout : Fin nout → ℕ)
    (Din : DCode (ZMod 2) (Fin nin) (↥((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act 0) → ZMod 2))
    (Dout : DCode (ZMod 2) (Fin nout)
      (↥((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act Rb.T) → ZMod 2))
    (hlin : Dout.enc 0 = 0) (det : ℕ → Finset ℕ) (lamDet : ℝ) (hlam : 0 < lamDet)
    (hio : (R'.toCircuit (StdLabel.gate (F := ZMod 2))).IOLabels ein eout)
    (h1 : FDCorrect (R'.toCircuit (StdLabel.gate (F := ZMod 2))) ein eout Din Dout
      (detFamily R'.T det lamDet)
      {(Rb.toCircuit (StdLabel.gate (F := ZMod 2))).evalFin
        ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act 0)
        ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act Rb.T)}) :
    (∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) →
      (cspOfGadget R' det lamDet).Satisfiable := by
  intro hx
  obtain ⟨z, hz⟩ := h63 hx
  obtain ⟨⟨o, ho, hout⟩, hdetc⟩ := h1 z
  rw [Set.mem_singleton_iff] at ho
  subst ho
  have hev : (Rb.toCircuit (StdLabel.gate (F := ZMod 2))).evalFin
      ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act 0)
      ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act Rb.T) z = 0 := by
    funext j
    exact hz j.1 j.2
  rw [hev, hlin] at hout
  set y : ℕ → ZMod 2 := Circuit.push ein (Din.enc z) with hy
  set τ : ℕ × ℕ → ZMod 2 := fun p => (R'.toCircuit G2).run y p.2 p.1 with hτ
  refine ⟨fun i => τ (R'.locs.get i), ?_⟩
  intro c hc
  simp only [cspOfGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  rcases hc with (⟨t, ht, a, ha, rfl⟩ | ⟨t, ht, hc⟩) | ⟨j, hj, rfl⟩
  · exact fault_ok R' hR' det lamDet y t ht a ha
  · split_ifs at hc with hcard
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [Finset.mem_sort, Finset.mem_filter] at hj
      have hloc : (j, t + 1) ∈ R'.locs := (mem_locs R' j (t + 1)).mpr ⟨ht, hj.2⟩
      refine zero_ok R' det lamDet τ (j, t + 1) hloc ?_
      have hE : (det (t + 1)).image (fun j => (j, t + 1)) ∈ detFamily R'.T det lamDet :=
        ⟨t + 1, by omega, ht, det (t + 1), subset_rfl, hcard, by ext; simp⟩
      have hnot := hdetc _ hE (j, t + 1) (Finset.mem_image_of_mem _ hj.1)
      simp only [Circuit.tranSupp, Set.mem_setOf_eq, not_and, not_not] at hnot
      exact hnot ht hj.2
    · simp at hc
  · rw [Finset.mem_sort] at hj
    have hloc : (j, R'.T) ∈ R'.locs := (mem_locs R' j R'.T).mpr ⟨le_rfl, hj⟩
    refine zero_ok R' det lamDet τ (j, R'.T) hloc ?_
    have hj' : j ∈ Set.range eout := by
      rw [hio.2.2.2]
      exact hj
    obtain ⟨i, rfl⟩ := hj'
    have := congrFun hout i
    exact this
