-- Prove2me | solution 1 for ArcKayles192.PSPACE.reductionInstance_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:08.086156+00:00
-- url     : https://prove2.me/submissions/75c1ddb4-9db6-4172-935f-37fe1e784b86

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_22.hex_b1.Def_ArcKayles192_PSPACE_ReductionInstance
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

namespace ArcKayles192.PSPACE.REDP

def E (n mp : ℕ) (inc : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  let R := mp + 2 * n + 2
  let K := 4 * n + 6
  let bB := 2 + mp
  let bV := 2 + 2 * mp
  let bT := bV + R
  let bF := bT + R
  let bY := bF + n
  let bZ := bY + K
  ((u == 0) && (v == 1)) ||
  ((u == 0) && decide (2 ≤ v) && decide (v < bB)) ||
  (decide (2 ≤ u) && decide (u < bB) && (v == u + mp)) ||
  (decide (bB ≤ u) && decide (u < bV) && decide (bV ≤ v) && decide (v < bT)) ||
  (decide (bV ≤ u) && decide (u < bT) && (v == u + R)) ||
  (decide (bV ≤ u) && decide (u < bT) && decide (bF ≤ v) && decide (v < bY) && (u - bV == v - bF)) ||
  (decide (bB ≤ u) && decide (u < bV) && decide (bF ≤ v) && decide (v < bY) && inc (u - bB) (v - bF)) ||
  ((u == 0) && decide (bY ≤ v) && decide (v < bZ)) ||
  (decide (bY ≤ u) && decide (u < bZ) && (v == u + K))

def A (n mp : ℕ) (inc : ℕ → ℕ → Bool) (u v : ℕ) : Bool := E n mp inc u v || E n mp inc v u

theorem E_iff (n mp : ℕ) (inc : ℕ → ℕ → Bool) (u v : ℕ) :
    E n mp inc u v = true ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ 2 ≤ v ∧ v < 2 + mp) ∨ (2 ≤ u ∧ u < 2 + mp ∧ v = u + mp) ∨
      (2 + mp ≤ u ∧ u < 2 + 2 * mp ∧ 2 + 2 * mp ≤ v ∧ v < 2 + 2 * mp + (mp + 2 * n + 2)) ∨
      (2 + 2 * mp ≤ u ∧ u < 2 + 2 * mp + (mp + 2 * n + 2) ∧ v = u + (mp + 2 * n + 2)) ∨
      (2 + 2 * mp ≤ u ∧ u < 2 + 2 * mp + (mp + 2 * n + 2) ∧
        2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) ≤ v ∧
        v < 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n ∧
        u - (2 + 2 * mp) = v - (2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2))) ∨
      ((2 + mp ≤ u ∧ u < 2 + 2 * mp ∧ 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) ≤ v ∧
        v < 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n) ∧
        inc (u - (2 + mp)) (v - (2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2))) = true) ∨
      (u = 0 ∧ 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n ≤ v ∧
        v < 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n + (4 * n + 6)) ∨
      (2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n ≤ u ∧
        u < 2 + 2 * mp + (mp + 2 * n + 2) + (mp + 2 * n + 2) + n + (4 * n + 6) ∧
        v = u + (4 * n + 6)) := by
  simp only [E, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, or_assoc]

set_option maxHeartbeats 4000000 in
theorem edgeRel_iff (ψ : PosCNF) (inc : ℕ → ℕ → Bool)
    (hinc : ∀ (j : Fin ψ.m) (i : Fin ψ.n), inc j.val i.val = decide (i ∈ ψ.clause j))
    (x y : Vtx ψ.n ψ.m) :
    edgeRel ψ x y ↔ E ψ.n ψ.m inc (vtxNat x) (vtxNat y) = true := by
  rw [E_iff]
  cases x <;> cases y
  case b.f j i =>
    have := hinc j i
    have hj := j.isLt; have hi := i.isLt
    simp only [edgeRel, vtxNat, Rc, Kc]
    rw [show 2 + ψ.m + j.val - (2 + ψ.m) = j.val by omega,
      show 2 + 2 * ψ.m + 2 * (ψ.m + 2 * ψ.n + 2) + i.val - (2 + 2 * ψ.m + (ψ.m + 2 * ψ.n + 2)
           + (ψ.m + 2 * ψ.n + 2)) = i.val by omega, this, decide_eq_true_eq]
    constructor
    · intro h; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_, ?_, ?_⟩, h⟩)))))) <;> omega
    · intro h; rcases h with h|h|h|h|h|h|h|h|h <;> first | exact h.2 | omega
  all_goals
    simp only [edgeRel, Fin.ext_iff, vIdx, Fin.val_mk]
    simp only [vtxNat, Rc, Kc]
    generalize inc _ _ = c
    cases c <;> (try simp only [Bool.true_eq_false, and_false, false_or, or_false, and_true, true_and, true_or, or_true, false_iff, true_iff, iff_true, iff_false]) <;> omega

end ArcKayles192.PSPACE.REDP

namespace ArcKayles192.PSPACE.REDP

def nOf (w : List Bool) : ℕ := w.idxOf false
def restOf (w : List Bool) : List Bool := w.drop (nOf w + 1)
def mOf (w : List Bool) : ℕ := (restOf w).idxOf false
def incOf (w : List Bool) : List Bool := (restOf w).drop (mOf w + 1)
def mpOf (w : List Bool) : ℕ := mOf w + 1 - mOf w % 2
def incF (w : List Bool) (j i : ℕ) : Bool :=
  (incOf w).getD ((if j < mOf w then j else 0) * nOf w + i) false
def NOf (w : List Bool) : ℕ :=
  2 + 2 * mpOf w + 2 * (mpOf w + 2 * nOf w + 2) + nOf w + 2 * (4 * nOf w + 6)
def oneEdgeEnc : List Bool := [true, true, false, false, true, true, false]
def G (w : List Bool) : List Bool :=
  if mOf w = 0 then oneEdgeEnc else
  List.replicate (NOf w) true ++ [false] ++
    (List.range (NOf w)).flatMap (fun u => (List.range (NOf w)).map
      (fun v => A (nOf w) (mpOf w) (incF w) u v))

theorem idxOf_rep (n : ℕ) (r : List Bool) :
    (List.replicate n true ++ false :: r).idxOf false = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.idxOf_cons_ne, ih]

theorem drop_rep (n : ℕ) (r : List Bool) :
    (List.replicate n true ++ false :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

def incList (φ : PosCNF) : List Bool :=
  (List.finRange φ.m).flatMap fun j => (List.finRange φ.n).map fun i => decide (i ∈ φ.clause j)

theorem enc_eq (φ : PosCNF) : PosCNF.enc φ =
    List.replicate φ.n true ++ false :: (List.replicate φ.m true ++ false :: incList φ) := by
  simp [PosCNF.enc, incList]

theorem nOf_enc (φ : PosCNF) : nOf (PosCNF.enc φ) = φ.n := by
  rw [nOf, enc_eq, idxOf_rep]
theorem restOf_enc (φ : PosCNF) : restOf (PosCNF.enc φ) =
    List.replicate φ.m true ++ false :: incList φ := by
  rw [restOf, nOf_enc, enc_eq, drop_rep]
theorem mOf_enc (φ : PosCNF) : mOf (PosCNF.enc φ) = φ.m := by
  rw [mOf, restOf_enc, idxOf_rep]
theorem incOf_enc (φ : PosCNF) : incOf (PosCNF.enc φ) = incList φ := by
  rw [incOf, restOf_enc, mOf_enc, drop_rep]

theorem flatten_getD (n : ℕ) : ∀ (rows : List (List Bool)), (∀ r ∈ rows, r.length = n) →
    ∀ (j i : ℕ), i < n → rows.flatten.getD (j * n + i) false = (rows.getD j []).getD i false
  | [], _, j, i, _ => by simp
  | r :: rows, h, j, i, hi => by
    have hr : r.length = n := h r (by simp)
    cases j with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    | succ j =>
      simp only [List.flatten_cons, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hr]; nlinarith),
        ← List.getD_eq_getElem?_getD, hr,
        show (j + 1) * n + i - n = j * n + i by rw [Nat.succ_mul]; omega]
      exact flatten_getD n rows (fun r hr => h r (by simp [hr])) j i hi

theorem incList_getD (φ : PosCNF) (j : Fin φ.m) (i : Fin φ.n) :
    (incList φ).getD (j.val * φ.n + i.val) false = decide (i ∈ φ.clause j) := by
  rw [incList, List.flatMap_def, flatten_getD φ.n _ (by simp) _ _ i.isLt]
  simp [List.getD_eq_getElem?_getD, j.isLt, i.isLt]

theorem mpOf_enc (φ : PosCNF) (hm : φ.m ≠ 0) : mpOf (PosCNF.enc φ) = (oddPad φ).m := by
  rw [mpOf, mOf_enc, oddPad_m]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h.1; omega
  · have : φ.m % 2 = 1 := by
      rcases Nat.even_or_odd φ.m with he | ho
      · exact absurd ⟨he, Nat.pos_of_ne_zero hm⟩ h
      · exact Nat.odd_iff.mp ho
    omega

theorem incF_enc (φ : PosCNF) (hm : φ.m ≠ 0) (j : Fin (oddPad φ).m) (i : Fin (oddPad φ).n) :
    incF (PosCNF.enc φ) j.val i.val = decide (i ∈ (oddPad φ).clause j) := by
  rw [incF, incOf_enc, mOf_enc, nOf_enc]
  by_cases hj : j.val < φ.m
  · rw [if_pos hj, oddPad_clause_of_lt φ j hj]
    exact incList_getD φ ⟨j.val, hj⟩ i
  · rw [if_neg hj, oddPad_clause_last φ (Nat.pos_of_ne_zero hm) j hj]
    exact incList_getD φ ⟨0, Nat.pos_of_ne_zero hm⟩ i

theorem edgeRel_ne (ψ : PosCNF) (x y : Vtx ψ.n ψ.m) (h : edgeRel ψ x y) : x ≠ y := by
  rintro rfl; cases x <;> simp [edgeRel] at h

theorem vtxNat_symm (ψ : PosCNF) (i : Fin (vertexCount ψ.n ψ.m)) :
    vtxNat ((vtxEquiv ψ.n ψ.m).symm i) = i.val := by
  have h := (vtxEquiv ψ.n ψ.m).apply_symm_apply i
  have h2 : (vtxEquiv ψ.n ψ.m) ((vtxEquiv ψ.n ψ.m).symm i) = vtxFin ((vtxEquiv ψ.n ψ.m).symm i) := rfl
  rw [h2] at h
  exact congrArg Fin.val h

theorem graphInstance_adj_eq (ψ : PosCNF) (inc : ℕ → ℕ → Bool)
    (hinc : ∀ (j : Fin ψ.m) (i : Fin ψ.n), inc j.val i.val = decide (i ∈ ψ.clause j))
    (i j : Fin (vertexCount ψ.n ψ.m)) :
    (graphInstance ψ).adj i j = A ψ.n ψ.m inc i.val j.val := by
  apply Bool.eq_iff_iff.mpr
  show @decide ((Gphi ψ).Adj ((vtxEquiv ψ.n ψ.m).symm i) ((vtxEquiv ψ.n ψ.m).symm j))
    (Classical.propDecidable _) = true ↔ _
  rw [@decide_eq_true_iff _ (Classical.propDecidable _), Gphi, SimpleGraph.fromRel_adj, A, Bool.or_eq_true,
    ← vtxNat_symm ψ i, ← vtxNat_symm ψ j, ← edgeRel_iff ψ inc hinc, ← edgeRel_iff ψ inc hinc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact edgeRel_ne ψ _ _ h
    · exact fun e => edgeRel_ne ψ _ _ h e.symm

theorem finRange_flatMap (N : ℕ) (f : ℕ → ℕ → Bool) :
    (List.finRange N).flatMap (fun i => (List.finRange N).map fun j => f i.val j.val) =
      (List.range N).flatMap (fun u => (List.range N).map (f u)) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1; funext i
  rw [List.map_map]; rfl

theorem G_correct (φ : PosCNF) : GraphInstance.enc (reductionInstance φ) = G (PosCNF.enc φ) := by
  unfold reductionInstance G
  rw [mOf_enc]
  by_cases hm : φ.m = 0
  · rw [if_pos hm, if_pos hm]; rfl
  · rw [if_neg hm, if_neg hm]
    have hinc := incF_enc φ hm
    have hN : NOf (PosCNF.enc φ) = vertexCount (oddPad φ).n (oddPad φ).m := by
      rw [NOf, mpOf_enc φ hm, nOf_enc, vertexCount, Rc, Kc, oddPad_n]
    simp only [GraphInstance.enc]
    rw [hN]
    have hadj : ∀ i j : Fin (graphInstance (oddPad φ)).n, (graphInstance (oddPad φ)).adj i j =
        A (oddPad φ).n (oddPad φ).m (incF (PosCNF.enc φ)) i.val j.val :=
      graphInstance_adj_eq (oddPad φ) _ hinc
    simp only [hadj]
    rw [finRange_flatMap, nOf_enc, mpOf_enc φ hm, oddPad_n]
    rfl

end ArcKayles192.PSPACE.REDP

namespace ArcKayles192.PSPACE.REDP

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

abbrev Bits := List Bool

theorem succ_ptime {γ : Type} {enc : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x enc encUnary) :
    ComputableTidilyInPolyTime (fun a => x a + 1) enc encUnary :=
  ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hx

theorem nOf_ptime : ComputableTidilyInPolyTime nOf encBits encUnary :=
  idxOfWithInput bitsToList (const false)

theorem restOf_ptime : ComputableTidilyInPolyTime restOf encBits encBits :=
  bitsDropWithInput id' (succ_ptime nOf_ptime)

theorem mOf_ptime : ComputableTidilyInPolyTime mOf encBits encUnary :=
  idxOfWithInput (bitsToList.comp restOf_ptime) (const false)

theorem incOf_ptime : ComputableTidilyInPolyTime incOf encBits encBits :=
  bitsDropWithInput restOf_ptime (succ_ptime mOf_ptime)

theorem mpOf_ptime : ComputableTidilyInPolyTime mpOf encBits encUnary := by
  unfold mpOf
  have hmod : ComputableTidilyInPolyTime (fun w => mOf w % 2) encBits encUnary :=
    unary_mod.comp (mOf_ptime.prod (const 2))
  have h1 := succ_ptime mOf_ptime
  exact unary_sub.comp (h1.prod hmod)

theorem incF_ptime {γ : Type} {enc : γ ↪ List Bool} {w : γ → Bits} {j i : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w enc encBits) (hj : ComputableTidilyInPolyTime j enc encUnary)
    (hi : ComputableTidilyInPolyTime i enc encUnary) :
    ComputableTidilyInPolyTime (fun a => incF (w a) (j a) (i a)) enc encBool := by
  unfold incF
  have hm := mOf_ptime.comp hw
  have hn := nOf_ptime.comp hw
  have hinc := incOf_ptime.comp hw
  have hidx : ComputableTidilyInPolyTime (fun a => if j a < mOf (w a) then j a else 0) enc encUnary :=
    ite_decide (unary_lt' hj hm) hj (const 0)
  have hidx2 : ComputableTidilyInPolyTime
      (fun a => (if j a < mOf (w a) then j a else 0) * nOf (w a) + i a) enc encUnary :=
    unary_add.comp ((unary_mul.comp (hidx.prod hn)).prod hi)
  exact bitsGetDWithInput hinc hidx2 false

theorem E_ptime {γ : Type} {enc : γ ↪ List Bool} {w : γ → Bits} {u v : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w enc encBits) (hu : ComputableTidilyInPolyTime u enc encUnary)
    (hv : ComputableTidilyInPolyTime v enc encUnary) :
    ComputableTidilyInPolyTime (fun a => E (nOf (w a)) (mpOf (w a)) (incF (w a)) (u a) (v a))
      enc encBool := by
  have hn := nOf_ptime.comp hw
  have hmp := mpOf_ptime.comp hw
  simp only [E]
  have hI := incF_ptime hw
    (unary_sub.comp (hu.prod (unary_add.comp ((const 2).prod hmp))))
    (unary_sub.comp (hv.prod (unary_add.comp ((unary_add.comp
      ((unary_add.comp ((const 2).prod (unary_mul.comp ((const 2).prod hmp)))).prod
        (unary_add.comp ((unary_add.comp (hmp.prod (unary_mul.comp ((const 2).prod hn)))).prod
          (const 2))))).prod
        (unary_add.comp ((unary_add.comp (hmp.prod (unary_mul.comp ((const 2).prod hn)))).prod
          (const 2)))))))
  fun_prop

end ArcKayles192.PSPACE.REDP

namespace ArcKayles192.PSPACE.REDP

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem A_ptime {γ : Type} {enc : γ ↪ List Bool} {w : γ → Bits} {u v : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w enc encBits) (hu : ComputableTidilyInPolyTime u enc encUnary)
    (hv : ComputableTidilyInPolyTime v enc encUnary) :
    ComputableTidilyInPolyTime (fun a => A (nOf (w a)) (mpOf (w a)) (incF (w a)) (u a) (v a))
      enc encBool :=
  bool_or.comp ((E_ptime hw hu hv).prod (E_ptime hw hv hu))

theorem NOf_ptime : ComputableTidilyInPolyTime NOf encBits encUnary := by
  have hn := nOf_ptime
  have hmp := mpOf_ptime
  unfold NOf
  fun_prop

theorem G_ptime : ComputableTidilyInPolyTime G encBits encBits := by
  have hN := NOf_ptime
  have hD : ComputableTidilyInPolyTime
      (fun w => (List.range (NOf w)).flatMap (fun u => (List.range (NOf w)).map
        (fun v => A (nOf w) (mpOf w) (incF w) u v))) encBits encBits := by
    refine flatMapToBitsWithInput
      (f := fun w u => (List.range (NOf w)).map (fun v => A (nOf w) (mpOf w) (incF w) u v))
      (range.comp hN) ?_
    refine mapToBitsWithInput
      (f := fun (q : Bits × ℕ) (v : ℕ) => A (nOf q.1) (mpOf q.1) (incF q.1) q.2 v)
      (range.comp (hN.comp (fst _ _))) ?_
    exact A_ptime ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)
  unfold G
  exact ite_decide (decide_eq' mOf_ptime (const 0)) (const oneEdgeEnc)
    (bitsAppend (bitsAppend ((bitsReplicate true).comp hN) (const [false])) hD)

theorem posCNF_enc_injective : Function.Injective PosCNF.enc := by
  intro φ ψ h
  have hn : φ.n = ψ.n := by rw [← nOf_enc φ, ← nOf_enc ψ, h]
  have hm : φ.m = ψ.m := by rw [← mOf_enc φ, ← mOf_enc ψ, h]
  have hi : incList φ = incList ψ := by rw [← incOf_enc φ, ← incOf_enc ψ, h]
  obtain ⟨n, m, c⟩ := φ
  obtain ⟨n', m', c'⟩ := ψ
  simp only at hn hm
  subst hn hm
  have hc : c = c' := by
    funext j
    ext i
    have h1 := incList_getD ⟨n, m, c⟩ j i
    have h2 := incList_getD ⟨n, m, c'⟩ j i
    rw [hi] at h1
    rw [h1] at h2
    simpa using h2
  rw [hc]

theorem graph_enc_eq (I : GraphInstance) : GraphInstance.enc I =
    List.replicate I.n true ++ false ::
      (List.finRange I.n).flatMap fun i => (List.finRange I.n).map fun j => I.adj i j := by
  simp [GraphInstance.enc]

theorem graph_getD (I : GraphInstance) (i j : Fin I.n) :
    ((GraphInstance.enc I).drop (I.n + 1)).getD (i.val * I.n + j.val) false = I.adj i j := by
  rw [graph_enc_eq, drop_rep, List.flatMap_def, flatten_getD I.n _ (by simp) _ _ j.isLt]
  simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt]

theorem graph_enc_injective : Function.Injective GraphInstance.enc := by
  intro I J h
  have hn : I.n = J.n := by
    have h1 := idxOf_rep I.n ((List.finRange I.n).flatMap fun i => (List.finRange I.n).map fun j => I.adj i j)
    have h2 := idxOf_rep J.n ((List.finRange J.n).flatMap fun i => (List.finRange J.n).map fun j => J.adj i j)
    rw [← graph_enc_eq] at h1 h2
    rw [← h1, ← h2, h]
  obtain ⟨n, a, s, r⟩ := I
  obtain ⟨n', a', s', r'⟩ := J
  simp only at hn
  subst hn
  have ha : a = a' := by
    funext i j
    have h1 := graph_getD ⟨n, a, s, r⟩ i j
    have h2 := graph_getD ⟨n, a', s', r'⟩ i j
    rw [h] at h1
    exact h1.symm.trans h2
  subst ha
  rfl

def encP : PosCNF ↪ List Bool := ⟨PosCNF.enc, posCNF_enc_injective⟩
def encG : GraphInstance ↪ List Bool := ⟨GraphInstance.enc, graph_enc_injective⟩

theorem red_tidy : ComputableTidilyInPolyTime reductionInstance encP encG :=
  (G_ptime.comp (encode encP)).of_enc_eq fun φ => G_correct φ

theorem red_tm2 :
    Nonempty (Turing.TM2ComputableInPolyTime PosCNF.enc GraphInstance.enc reductionInstance) :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr red_tidy)

end ArcKayles192.PSPACE.REDP

theorem solution :
    Nonempty (Turing.TM2ComputableInPolyTime ArcKayles192.PSPACE.PosCNF.enc
      ArcKayles192.PSPACE.GraphInstance.enc ArcKayles192.PSPACE.reductionInstance) :=
  ArcKayles192.PSPACE.REDP.red_tm2
