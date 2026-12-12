-- Prove2me | solution 1 for HKOT23.FiniteSampler.seed_gate_placement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:02.514426+00:00
-- url     : https://prove2.me/submissions/47e5fe32-3eba-48d8-9b28-e023953831c7

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

private def sumWires {a b N : ℕ} (e : Fin a ↪ Fin N) (f : Fin b ↪ Fin N)
    (h : ∀ i j, e i ≠ f j) : Fin (a+b) ↪ Fin N :=
  finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim e f,by
      rintro (x|x) (y|y) H
      · exact congrArg Sum.inl (e.injective H)
      · exact False.elim (h x y H)
      · exact False.elim (h y x H.symm)
      · exact congrArg Sum.inr (f.injective H)⟩

private theorem sumWires_left {a b N : ℕ} (e : Fin a ↪ Fin N) (f : Fin b ↪ Fin N)
    (h : ∀ i j, e i ≠ f j) (i : Fin a) :
    sumWires e f h (i.castAdd b) = e i := by
  change Sum.elim e f (finSumFinEquiv.symm (i.castAdd b)) = _
  rw [show i.castAdd b = finSumFinEquiv (Sum.inl i) from rfl,Equiv.symm_apply_apply]
  rfl

private theorem sumWires_right {a b N : ℕ} (e : Fin a ↪ Fin N) (f : Fin b ↪ Fin N)
    (h : ∀ i j, e i ≠ f j) (j : Fin b) :
    sumWires e f h (Fin.natAdd a j) = f j := by
  change Sum.elim e f (finSumFinEquiv.symm (Fin.natAdd a j)) = _
  rw [show Fin.natAdd a j = finSumFinEquiv (Sum.inr j) from rfl,Equiv.symm_apply_apply]
  rfl

theorem solution (h s q b : ℕ) (loc : Fin h ↪ Fin s) (target : Fin q ↪ Fin b) :
    let N := s+b+(h+1)
    let seedWire (i : Fin h) : Fin N := ((loc i).castAdd b).castAdd (h+1)
    let dataWire (i : Fin q) : Fin N := (Fin.natAdd s (target i)).castAdd (h+1)
    let ancWire (i : Fin h) : Fin N := Fin.natAdd (s+b) i.castSucc
    let flag : Fin N := Fin.natAdd (s+b) (Fin.last h)
    ∃ (E : Fin (h+1+h) ↪ Fin N) (f : Fin (q+1) ↪ Fin N),
      f (Fin.last q)=flag ∧ E ((Fin.last h).castAdd h)=flag ∧
      (∀ i, E (i.castSucc.castAdd h)=seedWire i) ∧
      (∀ i, E (Fin.natAdd (h+1) i)=ancWire i) ∧
      (∀ i, f i.castSucc=dataWire i) ∧
      ∀ i : Fin q, f i.castSucc ∉ Set.range E := by
  intro N seedWire dataWire ancWire flag
  let seed : Fin h ↪ Fin N := (loc.trans (Fin.castAddEmb b)).trans (Fin.castAddEmb (h+1))
  let data : Fin q ↪ Fin N := ⟨dataWire,fun i j H => by
    have H' := congrArg Fin.val H
    change s+(target i).val = s+(target j).val at H'
    exact target.injective (Fin.ext (by omega))⟩
  let anc : Fin h ↪ Fin N := ⟨ancWire,fun i j H => by
    have H' := congrArg Fin.val H
    change s+b+i.val=s+b+j.val at H'
    exact Fin.ext (by omega)⟩
  let v : Fin 1 ↪ Fin N := ⟨fun _ => flag,fun i j _ => Subsingleton.elim i j⟩
  have Hseed (i : Fin h) : (seed i).val < s := (loc i).isLt
  have Hdata (i : Fin q) : s ≤ (data i).val ∧ (data i).val < s+b := by
    change s ≤ s+(target i).val ∧ s+(target i).val < s+b
    have := (target i).isLt
    omega
  have Hanc (i : Fin h) : (anc i).val = s+b+i.val := rfl
  have Hflag (i : Fin 1) : (v i).val = s+b+h := rfl
  have Hsv (i j) : seed i ≠ v j := by
    intro H
    have E := congrArg Fin.val H
    rw [Hflag] at E
    have := Hseed i
    omega
  have Hdv (i j) : data i ≠ v j := by
    intro H
    have E := congrArg Fin.val H
    rw [Hflag] at E
    have := (Hdata i).2
    omega
  let R := sumWires seed v Hsv
  have HR (i : Fin (h+1)) (j : Fin h) : R i ≠ anc j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · change sumWires seed v Hsv (Fin.castAdd 1 k) ≠ anc j
      rw [sumWires_left]
      intro H
      have E := congrArg Fin.val H
      rw [Hanc] at E
      have := Hseed k
      omega
    · change sumWires seed v Hsv (Fin.natAdd h k) ≠ anc j
      rw [sumWires_right]
      intro H
      have E := congrArg Fin.val H
      rw [Hanc,Hflag] at E
      have := j.isLt
      omega
  let E := sumWires R anc HR
  let f := sumWires data v Hdv
  have hFlagF : f (Fin.last q) = flag := by
    change sumWires data v Hdv (Fin.natAdd q (0 : Fin 1)) = flag
    rw [sumWires_right]
    rfl
  have hFlagE : E ((Fin.last h).castAdd h) = flag := by
    change sumWires R anc HR ((Fin.natAdd h (0 : Fin 1)).castAdd h) = flag
    rw [sumWires_left]
    exact sumWires_right seed v Hsv 0
  have hSeed (i : Fin h) : E (i.castSucc.castAdd h)=seedWire i := by
    change sumWires R anc HR ((i.castAdd 1).castAdd h) = _
    rw [sumWires_left]
    exact sumWires_left seed v Hsv i
  have hAnc (i : Fin h) : E (Fin.natAdd (h+1) i)=ancWire i := sumWires_right R anc HR i
  have hData (i : Fin q) : f i.castSucc=dataWire i := sumWires_left data v Hdv i
  refine ⟨E,f,hFlagF,hFlagE,hSeed,hAnc,hData,?_⟩
  intro i
  rintro ⟨j,H⟩
  rw [hData] at H
  revert H
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · intro H
      change E (k.castSucc.castAdd h)=data i at H
      rw [hSeed] at H
      have H' : (seed k).val = (data i).val := congrArg Fin.val H
      have := Hseed k
      have := (Hdata i).1
      omega
    · intro H
      have E₀ : (Fin.natAdd h k : Fin (h+1)) = Fin.last h := Fin.ext
        (by have hk := k.isLt; change h+k.val=h; omega)
      rw [E₀,hFlagE] at H
      have H' : (v 0).val = (data i).val := congrArg Fin.val H
      rw [Hflag] at H'
      have := (Hdata i).2
      omega
  · intro H
    rw [hAnc] at H
    have H' : (anc j).val = (data i).val := congrArg Fin.val H
    rw [Hanc] at H'
    have := (Hdata i).2
    omega
