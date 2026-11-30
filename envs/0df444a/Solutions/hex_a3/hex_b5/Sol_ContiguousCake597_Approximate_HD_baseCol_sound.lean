-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.baseCol_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:13.410748+00:00
-- url     : https://prove2.me/submissions/452b1b9e-949f-46a4-9317-f3cb91e86def

import Definitions.hex_6d.hex_71.Def_ContiguousCake597_Approximate_HDBase

namespace ContiguousCake597.Approximate.HD.HB

def lc (t : Ty) (r : Fin 3 → ℕ) : Fin 4 :=
  lcore (fun i => decide (r i < 2 ∨ r i = 4)) (fun i => t.get i (decide (r i = 4))) t r

def validB (t : Ty) : Bool :=
  match t.slots with
  | [] => true
  | [_] => true
  | [(j, sj, f), (k, sk, g)] =>
      if j = k then decide (f = g)
      else decide (fb k g (third j k) = fb j f (third j k)) && decide (fb k g j = !(sj ^^ sk ^^ fb j f k))
  | _ => false

def degB (t : Ty) : ℕ := t.slots.length

def v3 (a b c : ℕ) : Fin 3 → ℕ := fun i => if i.val = 0 then a else if i.val = 1 then b else c

def b3 (a b c : Bool) : Fin 3 → Bool := fun i => if i.val = 0 then a else if i.val = 1 then b else c

def eList : List (Fin 3 → Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => b3 a b c

def cubes : List (Fin 3 → ℕ) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).map fun c => v3 a b c

def panB (cs : List (Fin 4)) : Bool := cs.contains 0 && cs.contains 1 && cs.contains 2 && cs.contains 3

def cornerCols (cf : (Fin 3 → ℕ) → Fin 4) (r : Fin 3 → ℕ) : List (Fin 4) :=
  eList.map fun e => cf (fun i => r i + (e i).toNat)

def noPanB (cf : (Fin 3 → ℕ) → Fin 4) : Bool := cubes.all fun r => !panB (cornerCols cf r)

def frames : List (Option Frame) := [none, some (false, false), some (false, true), some (true, false), some (true, true)]

def allTys : List Ty :=
  frames.flatMap fun a => frames.flatMap fun b => frames.flatMap fun c =>
  frames.flatMap fun d => frames.flatMap fun e => frames.map fun f => ⟨a, b, c, d, e, f⟩

def checkLocal : Bool := allTys.all fun t => !(validB t && degB t != 1) || noPanB (lc t)

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

def emptyTy : Ty := ⟨none, none, none, none, none, none⟩

def leadCol (t : Ty) (zm : Fin 3 → Bool) (r : Fin 3 → ℕ) : Fin 4 :=
  if zm 2 = true ∧ r 2 = 1 then 3 else if zm 1 = true ∧ r 1 = 1 then 2
  else if zm 0 = true ∧ r 0 = 1 then 1 else lc t r

def okR (zm : Fin 3 → Bool) (r : Fin 3 → ℕ) : Bool :=
  (!zm 0 || decide (1 ≤ r 0)) && (!zm 1 || decide (1 ≤ r 1)) && (!zm 2 || decide (1 ≤ r 2))

def noPanZB (t : Ty) (zm : Fin 3 → Bool) : Bool :=
  cubes.all fun r => !okR zm r || !panB (cornerCols (leadCol t zm) r)

def leadT0 : Ty := ⟨none, some (false, false), none, none, none, none⟩
def leadT1 : Ty := ⟨some (false, false), none, none, some (false, false), none, none⟩
def leadT2 : Ty := ⟨none, none, some (false, false), none, none, some (false, false)⟩

def checkLead : Bool :=
  noPanZB leadT0 (b3 true true true) && noPanZB leadT1 (b3 false true true) &&
  noPanZB leadT2 (b3 false false true)

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

theorem checkLocal_eq : checkLocal = true := by decide +kernel

theorem checkLead_eq : checkLead = true := by decide +kernel

theorem mem_frames (o : Option Frame) : o ∈ frames := by
  rcases o with _ | ⟨a, b⟩ <;> [simp [frames]; (cases a <;> cases b <;> simp [frames])]

theorem mem_allTys (t : Ty) : t ∈ allTys := by
  rcases t with ⟨a, b, c, d, e, f⟩
  simp only [allTys, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_frames _, b, mem_frames _, c, mem_frames _, d, mem_frames _, e, mem_frames _, f,
    mem_frames _, rfl⟩

theorem mem_cubes (r : Fin 3 → ℕ) (hr : ∀ i, r i < 4) : r ∈ cubes := by
  simp only [cubes, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨r 0, hr 0, r 1, hr 1, r 2, hr 2, ?_⟩
  funext i; fin_cases i <;> rfl

theorem mem_eList (e : Fin 3 → Bool) : e ∈ eList := by
  simp only [eList, List.mem_flatMap, List.mem_map]
  refine ⟨e 0, by cases e 0 <;> simp, e 1, by cases e 1 <;> simp, e 2, by cases e 2 <;> simp, ?_⟩
  funext i; fin_cases i <;> rfl

theorem panB_of (cf : (Fin 3 → ℕ) → Fin 4) (r : Fin 3 → ℕ)
    (hpan : ∀ c : Fin 4, ∃ e : Fin 3 → Bool, cf (fun i => r i + (e i).toNat) = c) :
    panB (cornerCols cf r) = true := by
  have hm : ∀ c : Fin 4, (cornerCols cf r).contains c = true := by
    intro c
    obtain ⟨e, he⟩ := hpan c
    rw [List.contains_iff_mem]
    exact List.mem_map.2 ⟨e, mem_eList e, he⟩
  simp only [panB, hm, Bool.and_self]

theorem local_noPan (t : Ty) (hv : validB t = true) (hd : degB t ≠ 1) (r : Fin 3 → ℕ)
    (hr : ∀ i, r i < 4)
    (hpan : ∀ c : Fin 4, ∃ e : Fin 3 → Bool, lc t (fun i => r i + (e i).toNat) = c) : False := by
  have h := checkLocal_eq
  simp only [checkLocal, List.all_eq_true] at h
  have h1 := h t (mem_allTys t)
  have hvd : (validB t && degB t != 1) = true := by simp [hv, hd]
  rw [hvd] at h1
  simp only [Bool.not_true, Bool.false_or, noPanB, List.all_eq_true] at h1
  have h2 := h1 r (mem_cubes r hr)
  rw [panB_of _ r hpan] at h2
  simp at h2

theorem lead_noPan_aux (t : Ty) (zm : Fin 3 → Bool) (hc : noPanZB t zm = true) (r : Fin 3 → ℕ)
    (hr : ∀ i, r i < 4) (hz : ∀ i, zm i = true → 1 ≤ r i)
    (hpan : ∀ c : Fin 4, ∃ e : Fin 3 → Bool, leadCol t zm (fun i => r i + (e i).toNat) = c) :
    False := by
  simp only [noPanZB, List.all_eq_true] at hc
  have h2 := hc r (mem_cubes r hr)
  have hok : okR zm r = true := by
    simp only [okR, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have key : ∀ i, zm i = false ∨ 1 ≤ r i := fun i => by
      by_cases h : zm i = true
      · exact Or.inr (hz i h)
      · exact Or.inl (by simpa using h)
    exact ⟨⟨key 0, key 1⟩, key 2⟩
  rw [hok, panB_of _ r hpan] at h2
  simp at h2

theorem lead_noPan (k : Fin 3) (r : Fin 3 → ℕ) (hr : ∀ i, r i < 4)
    (hz : ∀ i, (![b3 true true true, b3 false true true, b3 false false true] k) i = true → 1 ≤ r i)
    (hpan : ∀ c : Fin 4, ∃ e : Fin 3 → Bool,
      leadCol (![leadT0, leadT1, leadT2] k) (![b3 true true true, b3 false true true, b3 false false true] k)
        (fun i => r i + (e i).toNat) = c) : False := by
  have h := checkLead_eq
  simp only [checkLead, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  fin_cases k
  · exact lead_noPan_aux _ _ h0 r hr hz hpan
  · exact lead_noPan_aux _ _ h1 r hr hz hpan
  · exact lead_noPan_aux _ _ h2 r hr hz hpan

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

theorem tube_congr (j : Fin 3) (f : Frame) {r r' : Fin 3 → ℕ} (h : ∀ i, i ≠ j → r i = r' i) :
    tube j f r = tube j f r' := by
  unfold tube
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
    not_true_eq_false, false_and, if_false] <;>
    first
    | rw [h 1 (by decide), h 2 (by decide)]
    | rw [h 0 (by decide), h 2 (by decide)]
    | rw [h 0 (by decide), h 1 (by decide)]

theorem lcore_congr {g : Fin 3 → Bool} {pe pe' : Fin 3 → Option Frame} {t t' : Ty} {r r' : Fin 3 → ℕ}
    (h0 : g 0 = false → g 1 = false → g 2 = false → blockCol t r = blockCol t' r')
    (hx : g 0 = true → g 1 = false → g 2 = false → pe 0 = pe' 0 ∧ r 1 = r' 1 ∧ r 2 = r' 2)
    (hy : g 0 = false → g 1 = true → g 2 = false → pe 1 = pe' 1 ∧ r 0 = r' 0 ∧ r 2 = r' 2)
    (hz : g 0 = false → g 1 = false → g 2 = true → pe 2 = pe' 2 ∧ r 0 = r' 0 ∧ r 1 = r' 1) :
    lcore g pe t r = lcore g pe' t' r' := by
  unfold lcore
  cases h0' : g 0 <;> cases h1' : g 1 <;> cases h2' : g 2 <;> simp only
  · exact h0 h0' h1' h2'
  · obtain ⟨e, a, b⟩ := hz h0' h1' h2'
    rw [e]; cases pe' 2 with
    | none => rfl
    | some f => exact tube_congr 2 f (fun i hi => by fin_cases i <;> simp_all)
  · obtain ⟨e, a, b⟩ := hy h0' h1' h2'
    rw [e]; cases pe' 1 with
    | none => rfl
    | some f => exact tube_congr 1 f (fun i hi => by fin_cases i <;> simp_all)
  · obtain ⟨e, a, b⟩ := hx h0' h1' h2'
    rw [e]; cases pe' 0 with
    | none => rfl
    | some f => exact tube_congr 0 f (fun i hi => by fin_cases i <;> simp_all)

theorem fin3_funext {f g : Fin 3 → ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i <;> assumption

theorem col_local (G : LineGraph) (L A r p : Fin 3 → ℕ) (hp : ∀ i, p i + 1 = 4 * A i + r i)
    (hr : ∀ i, r i ≤ 4) (h1 : ∀ i, 1 ≤ p i) (hL : ∀ i, p i ≠ L i) :
    colAt G L p = lc (typ G (A 0) (A 1) (A 2)) r := by
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2
  have q0 := h1 0; have q1 := h1 1; have q2 := h1 2
  have l0 := hL 0; have l1 := hL 1; have l2 := hL 2
  unfold colAt lc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hg : (fun i => isGap (p i)) = (fun i => decide (r i < 2 ∨ r i = 4)) := by
    funext i
    have := hp i; have := hr i; have := h1 i
    unfold isGap; exact decide_eq_decide.2 (by omega)
  rw [hg]
  apply lcore_congr
  · intro g0 g1 g2
    simp only [decide_eq_false_iff_not] at g0 g1 g2
    rw [show p 0 / 4 = A 0 by omega, show p 1 / 4 = A 1 by omega, show p 2 / 4 = A 2 by omega,
      fin3_funext (f := fun i => p i % 4 + 1) (g := r) (by omega) (by omega)
        (by omega)]
  · intro g0 g1 g2
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at g0 g1 g2
    refine ⟨?_, by omega, by omega⟩
    simp only [gapEdge, latC, edge, Ty.get, typ, decide_true, decide_false, if_true, if_false,
      Fin.isValue, Fin.reduceEq, Bool.false_eq_true]
    rw [show p 1 / 4 = A 1 by omega, show p 2 / 4 = A 2 by omega]
    by_cases h4 : r 0 = 4
    · rw [decide_eq_true h4, if_pos rfl, show (p 0 + 1) / 4 - 1 = A 0 by omega]
    · rw [decide_eq_false h4, if_neg (by simp), if_neg (show A 0 ≠ 0 by omega),
        show (p 0 + 1) / 4 - 1 = A 0 - 1 by omega]
  · intro g0 g1 g2
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at g0 g1 g2
    refine ⟨?_, by omega, by omega⟩
    simp only [gapEdge, latC, edge, Ty.get, typ, decide_true, decide_false, if_true, if_false,
      Fin.isValue, Fin.reduceEq, Bool.false_eq_true]
    rw [show p 0 / 4 = A 0 by omega, show p 2 / 4 = A 2 by omega]
    by_cases h4 : r 1 = 4
    · rw [decide_eq_true h4, if_pos rfl, show (p 1 + 1) / 4 - 1 = A 1 by omega]
    · rw [decide_eq_false h4, if_neg (by simp), if_neg (show A 1 ≠ 0 by omega),
        show (p 1 + 1) / 4 - 1 = A 1 - 1 by omega]
  · intro g0 g1 g2
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at g0 g1 g2
    refine ⟨?_, by omega, by omega⟩
    simp only [gapEdge, latC, edge, Ty.get, typ, decide_true, decide_false, if_true, if_false,
      Fin.isValue, Fin.reduceEq, Bool.false_eq_true]
    rw [show p 0 / 4 = A 0 by omega, show p 1 / 4 = A 1 by omega]
    by_cases h4 : r 2 = 4
    · rw [decide_eq_true h4, if_pos rfl, show (p 2 + 1) / 4 - 1 = A 2 by omega]
    · rw [decide_eq_false h4, if_neg (by simp), if_neg (show A 2 ≠ 0 by omega),
        show (p 2 + 1) / 4 - 1 = A 2 - 1 by omega]

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

variable {G : LineGraph} {x y z : ℕ}

theorem edgeX_s3 (h : z = 4 ∧ y % 6 = 4) : edgeX G x y z = (G.prv (y / 6)).bind (fun u =>
      if min (6 * u + 1) (6 * (y / 6) + 4) ≤ x ∧ x < max (6 * u + 1) (6 * (y / 6) + 4)
      then some (false, decide (y / 6 < u)) else none) := by
  rw [edgeX, if_neg (by omega), if_pos h]

theorem edgeX_s6 (h1 : ¬ (z = 4 ∧ y % 6 = 4)) (h : y = 1 ∧ z = 1 ∧ (x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3)) :
    edgeX G x y z = if (G.prv (x / 6)).isSome then some (true, false) else none := by
  rw [edgeX, if_neg (by omega), if_neg h1, if_pos h]

theorem edgeX_none (h0 : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) (h1 : ¬ (z = 4 ∧ y % 6 = 4))
    (h2 : ¬ (y = 1 ∧ z = 1 ∧ (x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3))) : edgeX G x y z = none := by
  rw [edgeX, if_neg h0, if_neg h1, if_neg h2]

theorem edgeY_s1 (h : z = 1 ∧ x % 6 = 1 ∧ 1 ≤ y) :
    edgeY G x y z = (G.nxt (x / 6)).bind (fun v => if y < 6 * v + 4 then some (false, false) else none) := by
  rw [edgeY, if_neg (by omega), if_pos h]

theorem edgeY_s5 (h : z = 1 ∧ x % 6 = 4 ∧ 1 ≤ y) :
    edgeY G x y z = if (G.prv (x / 6)).isSome ∧ y < x then some (true, false) else none := by
  rw [edgeY, if_neg (by omega), if_neg (by omega), if_pos h]

theorem edgeY_none (h0 : ¬ (x = 1 ∧ y = 0 ∧ z = 0)) (h1 : ¬ (z = 1 ∧ x % 6 = 1 ∧ 1 ≤ y))
    (h2 : ¬ (z = 1 ∧ x % 6 = 4 ∧ 1 ≤ y)) : edgeY G x y z = none := by
  rw [edgeY, if_neg h0, if_neg h1, if_neg h2]

theorem edgeZ_s2 (h : x % 6 = 1 ∧ y % 6 = 4 ∧ 1 ≤ z ∧ z < 4) :
    edgeZ G x y z = if G.nxt (x / 6) = some (y / 6) then some (false, false) else none := by
  rw [edgeZ, if_neg (by omega), if_pos h]

theorem edgeZ_s4 (h : x % 6 = 4 ∧ y = x ∧ 1 ≤ z ∧ z < 4) :
    edgeZ G x y z = if (G.prv (x / 6)).isSome then some (true, false) else none := by
  rw [edgeZ, if_neg (by omega), if_neg (by omega), if_pos h]

theorem edgeZ_none (h0 : ¬ (x = 1 ∧ y = 1 ∧ z = 0)) (h1 : ¬ (x % 6 = 1 ∧ y % 6 = 4 ∧ 1 ≤ z ∧ z < 4))
    (h2 : ¬ (x % 6 = 4 ∧ y = x ∧ 1 ≤ z ∧ z < 4)) : edgeZ G x y z = none := by
  rw [edgeZ, if_neg h0, if_neg h1, if_neg h2]

theorem edgeX_none_z (hz : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4) : edgeX G x y z = none :=
  edgeX_none (by omega) (by omega) (by omega)

theorem edgeY_none_z (hz : z ≠ 0 ∧ z ≠ 1) : edgeY G x y z = none :=
  edgeY_none (by omega) (by omega) (by omega)

theorem edgeZ_none_z (hz : 4 ≤ z) : edgeZ G x y z = none :=
  edgeZ_none (by omega) (by omega) (by omega)

theorem typ_eq (G : LineGraph) (x y z : ℕ) : typ G x y z =
    ⟨if x = 0 then none else edgeX G (x - 1) y z, edgeX G x y z,
     if y = 0 then none else edgeY G x (y - 1) z, edgeY G x y z,
     if z = 0 then none else edgeZ G x y (z - 1), edgeZ G x y z⟩ := rfl

theorem prv_lt {u v : ℕ} (h : G.prv v = some u) : u < G.V ∧ v < G.V ∧ u ≠ v :=
  G.nxt_lt u v ((G.nxt_prv u v).2 h)

theorem prv_isSome_lt {v : ℕ} (h : (G.prv v).isSome = true) : v < G.V := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  exact (prv_lt hu).2.1

theorem nxt_isSome_lt {u : ℕ} (h : (G.nxt u).isSome = true) : u < G.V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  exact (G.nxt_lt u v hv).1

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

def leadPt (x y z : ℕ) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 0)

def RGoodT (G : LineGraph) (x y z : ℕ) (t : Ty) : Prop :=
  validB t = true ∧
  (t ≠ emptyTy → ¬ leadPt x y z →
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ≤ 6 * G.V ∧ y ≤ 6 * G.V ∧ z ≤ 4) ∧
  (degB t = 1 → ¬ leadPt x y z → ∃ w, x = 6 * w + 1 ∧ y = 1 ∧ z = 1 ∧ G.End w)

def RGood (G : LineGraph) (x y z : ℕ) : Prop := RGoodT G x y z (typ G x y z)

theorem rgoodT_empty {G : LineGraph} {x y z : ℕ} : RGoodT G x y z emptyTy :=
  ⟨by decide, fun h => absurd rfl h, fun h => absurd h (by decide)⟩

theorem rgoodT_of {G : LineGraph} {x y z : ℕ} (t : Ty)
    (hv : validB t = true) (hd : degB t ≠ 1)
    (hb : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ≤ 6 * G.V ∧ y ≤ 6 * G.V ∧ z ≤ 4) : RGoodT G x y z t :=
  ⟨hv, fun _ _ => hb, fun h' => absurd h' hd⟩

theorem rgood_empty {G : LineGraph} {x y z : ℕ} (h : typ G x y z = emptyTy) : RGood G x y z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; decide
  · intro h'; exact absurd h h'
  · rw [h]; intro h'; exact absurd h' (by decide)

theorem rgood_of {G : LineGraph} {x y z : ℕ} (t : Ty) (h : typ G x y z = t)
    (hv : validB t = true) (hd : degB t ≠ 1)
    (hb : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ≤ 6 * G.V ∧ y ≤ 6 * G.V ∧ z ≤ 4) : RGood G x y z := by
  refine ⟨h ▸ hv, fun _ _ => hb, ?_⟩
  rw [h]; intro h'; exact absurd h' hd

theorem typ_z0 (G : LineGraph) (x y : ℕ) (h : ¬ leadPt x y 0) : typ G x y 0 = emptyTy := by
  unfold leadPt at h
  rw [typ_eq, emptyTy, if_pos rfl]
  have e1 : edgeX G x y 0 = none := edgeX_none (by omega) (by omega) (by omega)
  have e2 : edgeY G x y 0 = none := edgeY_none (by omega) (by omega) (by omega)
  have e3 : edgeZ G x y 0 = none := edgeZ_none (by omega) (by omega) (by omega)
  rw [e1, e2, e3]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [hx, hy, if_true, if_false]
  · rw [edgeY_none (by omega) (by omega) (by omega)]
  · rw [edgeX_none (by omega) (by omega) (by omega)]
  · rw [edgeX_none (by omega) (by omega) (by omega), edgeY_none (by omega) (by omega) (by omega)]

theorem typ_lead0 (G : LineGraph) : typ G 0 0 0 = leadT0 := by
  simp [typ, edgeX, edgeY, edgeZ, leadT0]

theorem typ_lead1 (G : LineGraph) : typ G 1 0 0 = leadT1 := by
  simp [typ, edgeX, edgeY, edgeZ, leadT1]

theorem typ_lead2 (G : LineGraph) : typ G 1 1 0 = leadT2 := by
  simp [typ, edgeX, edgeY, edgeZ, leadT2]

theorem rgood_z0 (G : LineGraph) (x y : ℕ) : RGood G x y 0 := by
  by_cases h : leadPt x y 0
  · have hl := h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨by rw [typ_lead0]; decide, fun _ h => absurd hl h, fun _ h => absurd hl h⟩
    · exact ⟨by rw [typ_lead1]; decide, fun _ h => absurd hl h, fun _ h => absurd hl h⟩
    · exact ⟨by rw [typ_lead2]; decide, fun _ h => absurd hl h, fun _ h => absurd hl h⟩
  · exact rgood_empty (typ_z0 G x y h)

theorem rgood_z5 (G : LineGraph) (x y z : ℕ) (hz : 5 ≤ z) : RGood G x y z := by
  apply rgood_empty
  have h1 : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by omega
  have h2 : z ≠ 0 ∧ z ≠ 1 := by omega
  rw [typ_eq, emptyTy, if_neg (show z ≠ 0 by omega), edgeZ_none_z (show 4 ≤ z - 1 by omega), edgeZ_none_z (show 4 ≤ z by omega)]
  simp only [edgeX_none_z h1, edgeY_none_z h2, ite_self]

theorem rgood_z23 (G : LineGraph) (x y z : ℕ) (hz : 2 ≤ z) (hz' : z ≤ 3) : RGood G x y z := by
  have hzz : edgeZ G x y (z - 1) = edgeZ G x y z := by
    by_cases h2 : x % 6 = 1 ∧ y % 6 = 4
    · rw [edgeZ_s2 (by omega), edgeZ_s2 (by omega)]
    · by_cases h4 : x % 6 = 4 ∧ y = x
      · rw [edgeZ_s4 (by omega), edgeZ_s4 (by omega)]
      · rw [edgeZ_none (by omega) (by omega) (by omega), edgeZ_none (by omega) (by omega) (by omega)]
  have ht : typ G x y z = ⟨none, none, none, none, edgeZ G x y z, edgeZ G x y z⟩ := by
    have h1 : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by omega
    have h2 : z ≠ 0 ∧ z ≠ 1 := by omega
    rw [typ_eq, if_neg (show z ≠ 0 by omega), hzz]
    simp only [edgeX_none_z h1, edgeY_none_z h2, ite_self]
  cases hE : edgeZ G x y z with
  | none => exact rgood_empty (by rw [ht, hE]; rfl)
  | some f =>
    refine rgood_of _ (by rw [ht, hE]) (by simp [validB, Ty.slots]) (by simp [degB, Ty.slots]) ?_
    by_cases h2 : x % 6 = 1 ∧ y % 6 = 4
    · rw [edgeZ_s2 (by omega)] at hE
      split_ifs at hE with hn
      have hl := G.nxt_lt _ _ hn
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h4 : x % 6 = 4 ∧ y = x
      · rw [edgeZ_s4 (by omega)] at hE
        split_ifs at hE with hn
        have hl := prv_isSome_lt hn
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rw [edgeZ_none (by omega) (by omega) (by omega)] at hE
        exact absurd hE (by simp)

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

theorem typ_z4 (G : LineGraph) (x y : ℕ) : typ G x y 4 =
    ⟨if x = 0 then none else edgeX G (x - 1) y 4, edgeX G x y 4, none, none, edgeZ G x y 3, none⟩ := by
  have h2 : (4 : ℕ) ≠ 0 ∧ (4 : ℕ) ≠ 1 := by omega
  rw [typ_eq, if_neg (show (4 : ℕ) ≠ 0 by omega), edgeZ_none_z (show 4 ≤ 4 by omega)]
  simp only [edgeY_none_z h2, ite_self]

theorem ex_s3 {G : LineGraph} {x y u : ℕ} (hy : y % 6 = 4) (hp : G.prv (y / 6) = some u) :
    edgeX G x y 4 = if min (6 * u + 1) (6 * (y / 6) + 4) ≤ x ∧ x < max (6 * u + 1) (6 * (y / 6) + 4)
      then some (false, decide (y / 6 < u)) else none := by
  rw [edgeX_s3 ⟨rfl, hy⟩, hp]; rfl

theorem rgood_z4 (G : LineGraph) (x y : ℕ) : RGood G x y 4 := by
  show RGoodT G x y 4 (typ G x y 4)
  rw [typ_z4]
  by_cases hy : y % 6 = 4
  swap
  · have e1 : ∀ x', edgeX G x' y 4 = none := fun x' => edgeX_none (by omega) (by omega) (by omega)
    have e2 : edgeZ G x y 3 = none := edgeZ_none (by omega) (by omega) (by omega)
    simp only [e1, e2, ite_self]
    exact rgoodT_empty
  obtain ⟨v, hv⟩ : ∃ v, y / 6 = v := ⟨_, rfl⟩
  have hyv : y = 6 * v + 4 := by omega
  cases hp : G.prv (y / 6) with
  | none =>
    have e1 : ∀ x', edgeX G x' y 4 = none := fun x' => by rw [edgeX_s3 ⟨rfl, hy⟩, hp]; rfl
    have e2 : edgeZ G x y 3 = none := by
      by_cases h1 : x % 6 = 1
      · rw [edgeZ_s2 (by omega), if_neg]
        intro hn; rw [(G.nxt_prv _ _).1 hn] at hp; exact absurd hp (by simp)
      · by_cases h4 : x % 6 = 4 ∧ y = x
        · rw [edgeZ_s4 (by omega), if_neg]
          rw [← h4.2, hp]; simp
        · exact edgeZ_none (by omega) (by omega) (by omega)
    simp only [e1, e2, ite_self]; exact rgoodT_empty
  | some u =>
    rw [hv] at hp
    have hl := prv_lt hp
    have hnu : ∀ w, G.nxt w = some v ↔ w = u := fun w => by
      rw [G.nxt_prv, hp]; simp [eq_comm]
    have exs : ∀ x', edgeX G x' y 4 = if min (6 * u + 1) (6 * v + 4) ≤ x' ∧ x' < max (6 * u + 1) (6 * v + 4)
        then some (false, decide (v < u)) else none := fun x' => by
      rw [ex_s3 hy (by rw [hv]; exact hp), hv]
    simp only [exs]
    by_cases ha : x = 6 * u + 1
    · have e2 : edgeZ G x y 3 = some (false, false) := by
        rw [edgeZ_s2 (by omega), if_pos]
        rw [hv, hnu]; omega
      rw [e2]
      rcases Nat.lt_or_gt_of_ne hl.2.2 with huv | huv
      · have hd : decide (v < u) = false := by simp; omega
        rw [if_neg (show x ≠ 0 by omega), if_neg (by omega), if_pos (by omega), hd]
        refine rgoodT_of _ (by decide) (by decide) ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hd : decide (v < u) = true := by simp; omega
        rw [if_neg (show x ≠ 0 by omega), if_pos (by omega), if_neg (by omega), hd]
        refine rgoodT_of _ (by decide) (by decide) ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases hb : x = 6 * v + 4
    · have e2 : edgeZ G x y 3 = some (true, false) := by
        rw [edgeZ_s4 (by omega), if_pos]
        rw [show x / 6 = v by omega, hp]; rfl
      rw [e2]
      rcases Nat.lt_or_gt_of_ne hl.2.2 with huv | huv
      · have hd : decide (v < u) = false := by simp; omega
        rw [if_neg (show x ≠ 0 by omega), if_pos (by omega), if_neg (by omega), hd]
        refine rgoodT_of _ (by decide) (by decide) ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hd : decide (v < u) = true := by simp; omega
        rw [if_neg (show x ≠ 0 by omega), if_neg (by omega), if_pos (by omega), hd]
        refine rgoodT_of _ (by decide) (by decide) ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have e2 : edgeZ G x y 3 = none := by
        by_cases h1 : x % 6 = 1
        · rw [edgeZ_s2 (by omega), if_neg]
          rw [hv, hnu]; omega
        · exact edgeZ_none (by omega) (by omega) (by omega)
      rw [e2]
      by_cases hin : min (6 * u + 1) (6 * v + 4) < x ∧ x < max (6 * u + 1) (6 * v + 4)
      · rw [if_neg (show x ≠ 0 by omega), if_pos (by omega), if_pos (by omega)]
        refine rgoodT_of _ (by cases decide (v < u) <;> decide) (by cases decide (v < u) <;> decide) ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hx' : ¬ (min (6 * u + 1) (6 * v + 4) ≤ x ∧ x < max (6 * u + 1) (6 * v + 4)) := by omega
        rw [if_neg hx']
        by_cases hx0 : x = 0
        · rw [if_pos hx0]; exact rgoodT_empty
        · rw [if_neg hx0, if_neg (by omega)]
          exact rgoodT_empty

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

theorem typ_z1 (G : LineGraph) (x y : ℕ) : typ G x y 1 =
    ⟨if x = 0 then none else edgeX G (x - 1) y 1, edgeX G x y 1,
     if y = 0 then none else edgeY G x (y - 1) 1, edgeY G x y 1, edgeZ G x y 0, edgeZ G x y 1⟩ := by
  rw [typ_eq, if_neg (show (1 : ℕ) ≠ 0 by omega)]

theorem ez0 (G : LineGraph) (x y : ℕ) :
    edgeZ G x y 0 = if x = 1 ∧ y = 1 then some (false, false) else none := by
  by_cases h : x = 1 ∧ y = 1
  · rw [if_pos h, edgeZ, if_pos ⟨h.1, h.2, rfl⟩]
  · rw [if_neg h]; exact edgeZ_none (by omega) (by omega) (by omega)

theorem rgood_z1_y0 (G : LineGraph) (x : ℕ) : RGood G x 0 1 := by
  show RGoodT G x 0 1 (typ G x 0 1)
  have e1 : ∀ x', edgeX G x' 0 1 = none := fun x' => edgeX_none (by omega) (by omega) (by omega)
  rw [typ_z1, e1, e1, if_pos rfl, edgeY_none (x := x) (y := 0) (z := 1) (by omega) (by omega) (by omega),
    ez0, if_neg (show ¬ (x = 1 ∧ 0 = 1) by omega),
    edgeZ_none (x := x) (y := 0) (z := 1) (by omega) (by omega) (by omega)]
  simp only [ite_self]
  exact rgoodT_empty

theorem rgood_z1_m05 (G : LineGraph) (x y : ℕ) (hx : x % 6 = 0 ∨ x % 6 = 5) : RGood G x y 1 := by
  show RGoodT G x y 1 (typ G x y 1)
  have e1 : edgeX G x y 1 = none := edgeX_none (by omega) (by omega) (by omega)
  have e2 : (if x = 0 then none else edgeX G (x - 1) y 1) = none := by
    by_cases h : x = 0
    · rw [if_pos h]
    · rw [if_neg h]; exact edgeX_none (by omega) (by omega) (by omega)
  have e3 : ∀ y', edgeY G x y' 1 = none := fun y' => edgeY_none (by omega) (by omega) (by omega)
  have e4 : edgeZ G x y 1 = none := edgeZ_none (by omega) (by omega) (by omega)
  rw [typ_z1, e1, e2, e3, e3, ez0, if_neg (show ¬ (x = 1 ∧ y = 1) by omega), e4]
  simp only [ite_self]
  exact rgoodT_empty

theorem rgood_z1_m23 (G : LineGraph) (x y : ℕ) (hx : x % 6 = 2 ∨ x % 6 = 3) : RGood G x y 1 := by
  show RGoodT G x y 1 (typ G x y 1)
  have e3 : ∀ y', edgeY G x y' 1 = none := fun y' => edgeY_none (by omega) (by omega) (by omega)
  have e4 : edgeZ G x y 1 = none := edgeZ_none (by omega) (by omega) (by omega)
  rw [typ_z1, e3, e3, ez0, if_neg (show ¬ (x = 1 ∧ y = 1) by omega), e4, if_neg (show x ≠ 0 by omega)]
  simp only [ite_self]
  by_cases hy : y = 1
  · rw [edgeX_s6 (x := x) (by omega) (by omega), edgeX_s6 (x := x - 1) (by omega) (by omega),
      show (x - 1) / 6 = x / 6 by omega]
    by_cases hp : (G.prv (x / 6)).isSome
    · rw [if_pos hp]
      have := prv_isSome_lt hp
      exact rgoodT_of _ (by decide) (by decide) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg hp]; exact rgoodT_empty
  · rw [edgeX_none (x := x) (y := y) (z := 1) (by omega) (by omega) (by omega),
      edgeX_none (x := x - 1) (y := y) (z := 1) (by omega) (by omega) (by omega)]
    exact rgoodT_empty

theorem rgood_z1_m4 (G : LineGraph) (x y : ℕ) (hx : x % 6 = 4) (hy1 : 1 ≤ y) : RGood G x y 1 := by
  show RGoodT G x y 1 (typ G x y 1)
  rw [typ_z1, ez0, if_neg (show ¬ (x = 1 ∧ y = 1) by omega),
    edgeX_none (x := x) (y := y) (z := 1) (by omega) (by omega) (by omega),
    if_neg (show x ≠ 0 by omega), if_neg (show y ≠ 0 by omega), edgeY_s5 (y := y) ⟨rfl, hx, hy1⟩]
  have hxv : (x - 1) / 6 = x / 6 := by omega
  cases hp : G.prv (x / 6) with
  | none =>
    have e1 : edgeX G (x - 1) y 1 = none := by
      by_cases hy : y = 1
      · rw [edgeX_s6 (by omega) (by omega), hxv, hp]; rfl
      · exact edgeX_none (by omega) (by omega) (by omega)
    have e2 : edgeY G x (y - 1) 1 = none := by
      by_cases hy : y = 1
      · exact edgeY_none (by omega) (by omega) (by omega)
      · rw [edgeY_s5 ⟨rfl, hx, by omega⟩, hp]; rfl
    have e3 : edgeZ G x y 1 = none := by
      by_cases hy : y = x
      · rw [edgeZ_s4 (by omega), hp]; rfl
      · exact edgeZ_none (by omega) (by omega) (by omega)
    rw [e1, e2, e3]
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false]
    exact rgoodT_empty
  | some u =>
    have hl := prv_lt hp
    have hb : ∀ {y'}, y' ≤ x → 1 ≤ y' → 1 ≤ x ∧ 1 ≤ y' ∧ 1 ≤ 1 ∧ x ≤ 6 * G.V ∧ y' ≤ 6 * G.V ∧ 1 ≤ 4 := by
      intro y' hy' hy''; omega
    simp only [Option.isSome_some, true_and]
    by_cases hy : y = 1
    · subst hy
      rw [edgeX_s6 (by omega) (by omega), hxv, hp,
        edgeY_none (x := x) (y := 0) (z := 1) (by omega) (by omega) (by omega),
        edgeZ_none (x := x) (y := 1) (z := 1) (by omega) (by omega) (by omega), if_pos (show 1 < x by omega)]
      simp only [Option.isSome_some, if_true]
      exact rgoodT_of _ (by decide) (by decide) (hb (by omega) le_rfl)
    rw [edgeX_none (x := x - 1) (y := y) (z := 1) (by omega) (by omega) (by omega),
      edgeY_s5 (y := y - 1) ⟨rfl, hx, by omega⟩, hp]
    simp only [Option.isSome_some, true_and]
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · rw [if_pos hyx, if_pos (show y - 1 < x by omega),
        edgeZ_none (x := x) (y := y) (z := 1) (by omega) (by omega) (by omega)]
      exact rgoodT_of _ (by decide) (by decide) (hb hyx.le hy1)
    · rw [if_neg (show ¬ y < x by omega), if_pos (show y - 1 < x by omega), edgeZ_s4 (by omega), hp]
      simp only [Option.isSome_some, if_true]
      exact rgoodT_of _ (by decide) (by decide) (hb hyx.le hy1)
    · rw [if_neg (show ¬ y < x by omega), if_neg (show ¬ y - 1 < x by omega),
        edgeZ_none (x := x) (y := y) (z := 1) (by omega) (by omega) (by omega)]
      exact rgoodT_empty

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD.HB

theorem rgood_z1_port (G : LineGraph) (hV : 0 < G.V) (h0 : G.prv 0 = none) (x : ℕ) (hx : x % 6 = 1) :
    RGood G x 1 1 := by
  show RGoodT G x 1 1 (typ G x 1 1)
  rw [typ_z1, ez0, if_neg (show x ≠ 0 by omega), if_neg (show (1 : ℕ) ≠ 0 by omega),
    edgeX_none (x := x - 1) (y := 1) (z := 1) (by omega) (by omega) (by omega),
    edgeX_s6 (x := x) (by omega) (by omega), edgeY_none (x := x) (y := 0) (z := 1) (by omega) (by omega) (by omega),
    edgeY_s1 (y := 1) ⟨rfl, hx, le_rfl⟩, edgeZ_none (x := x) (y := 1) (z := 1) (by omega) (by omega) (by omega)]
  obtain ⟨u, hu⟩ : ∃ u, x / 6 = u := ⟨_, rfl⟩
  have hxu : x = 6 * u + 1 := by omega
  rw [hu]
  by_cases hx1 : x = 1
  · have hu0 : u = 0 := by omega
    subst hu0
    rw [h0, if_pos (show x = 1 ∧ (1 : ℕ) = 1 from ⟨hx1, rfl⟩)]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    cases hn : G.nxt 0 with
    | none =>
      refine ⟨by decide, fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        fun _ _ => ⟨0, by omega, rfl, rfl, hV, Or.inr ⟨rfl, hn⟩⟩⟩
    | some v =>
      dsimp only [Option.bind]
      rw [if_pos (show 1 < 6 * v + 4 by omega)]
      exact rgoodT_of _ (by decide) (by decide) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [if_neg (show ¬ (x = 1 ∧ (1 : ℕ) = 1) by omega)]
    have hu0 : u ≠ 0 := by omega
    have hend : u < G.V → ((G.nxt u).isSome ≠ (G.prv u).isSome) → G.End u :=
      fun hlt hne => ⟨hlt, Or.inl ⟨hu0, hne⟩⟩
    cases hp : G.prv u with
    | none =>
      cases hn : G.nxt u with
      | none => exact rgoodT_empty
      | some v =>
        have hl := G.nxt_lt _ _ hn
        dsimp only [Option.bind]
        rw [if_pos (show 1 < 6 * v + 4 by omega)]
        refine ⟨by decide, fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          fun _ _ => ⟨u, hxu, rfl, rfl, hend hl.1 (by simp [hn, hp])⟩⟩
    | some w =>
      have hl := prv_lt hp
      simp only [Option.isSome_some, if_true]
      cases hn : G.nxt u with
      | none =>
        refine ⟨by decide, fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          fun _ _ => ⟨u, hxu, rfl, rfl, hend hl.2.1 (by simp [hn, hp])⟩⟩
      | some v =>
        dsimp only [Option.bind]
        rw [if_pos (show 1 < 6 * v + 4 by omega)]
        exact rgoodT_of _ (by decide) (by decide) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem rgood_z1_s1 (G : LineGraph) (x y : ℕ) (hx : x % 6 = 1) (hy : 2 ≤ y) : RGood G x y 1 := by
  show RGoodT G x y 1 (typ G x y 1)
  rw [typ_z1, ez0, if_neg (show x ≠ 0 by omega), if_neg (show y ≠ 0 by omega),
    if_neg (show ¬ (x = 1 ∧ y = 1) by omega),
    edgeX_none (x := x - 1) (y := y) (z := 1) (by omega) (by omega) (by omega),
    edgeX_none (x := x) (y := y) (z := 1) (by omega) (by omega) (by omega),
    edgeY_s1 (y := y) ⟨rfl, hx, by omega⟩, edgeY_s1 (y := y - 1) ⟨rfl, hx, by omega⟩]
  obtain ⟨u, hu⟩ : ∃ u, x / 6 = u := ⟨_, rfl⟩
  rw [hu]
  have ez : edgeZ G x y 1 = if y % 6 = 4 ∧ G.nxt u = some (y / 6) then some (false, false) else none := by
    by_cases h4 : y % 6 = 4
    · rw [edgeZ_s2 ⟨hx, h4, le_rfl, by omega⟩, hu]
      by_cases hn : G.nxt u = some (y / 6)
      · rw [if_pos hn, if_pos ⟨h4, hn⟩]
      · rw [if_neg hn, if_neg (fun h => hn h.2)]
    · rw [edgeZ_none (by omega) (by omega) (by omega), if_neg (fun h => h4 h.1)]
  rw [ez]
  cases hn : G.nxt u with
  | none =>
    rw [if_neg (by simp)]
    exact rgoodT_empty
  | some v =>
    have hl := G.nxt_lt _ _ hn
    dsimp only [Option.bind]
    rcases lt_trichotomy y (6 * v + 4) with h | h | h
    · rw [if_pos h, if_pos (show y - 1 < 6 * v + 4 by omega), if_neg (by simp; omega)]
      exact rgoodT_of _ (by decide) (by decide) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg (show ¬ y < 6 * v + 4 by omega), if_pos (show y - 1 < 6 * v + 4 by omega),
        if_pos (by simp; omega)]
      exact rgoodT_of _ (by decide) (by decide) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg (show ¬ y < 6 * v + 4 by omega), if_neg (show ¬ y - 1 < 6 * v + 4 by omega),
        if_neg (by simp; omega)]
      exact rgoodT_empty

theorem rgood (G : LineGraph) (hV : 0 < G.V) (h0 : G.prv 0 = none) (x y z : ℕ) : RGood G x y z := by
  rcases (show z = 0 ∨ z = 1 ∨ (2 ≤ z ∧ z ≤ 3) ∨ z = 4 ∨ 5 ≤ z by omega) with hz | hz | hz | hz | hz
  · subst hz; exact rgood_z0 G x y
  · subst hz
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy; exact rgood_z1_y0 G x
    have : x % 6 < 6 := Nat.mod_lt _ (by omega)
    rcases (show x % 6 = 0 ∨ x % 6 = 5 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 1 by omega)
      with h | h | h | h | h | h
    · exact rgood_z1_m05 G x y (Or.inl h)
    · exact rgood_z1_m05 G x y (Or.inr h)
    · exact rgood_z1_m23 G x y (Or.inl h)
    · exact rgood_z1_m23 G x y (Or.inr h)
    · exact rgood_z1_m4 G x y h hy
    · rcases (show y = 1 ∨ 2 ≤ y by omega) with hy1 | hy1
      · subst hy1; exact rgood_z1_port G hV h0 x h
      · exact rgood_z1_s1 G x y h hy1
  · exact rgood_z23 G x y z hz.1 hz.2
  · subst hz; exact rgood_z4 G x y
  · exact rgood_z5 G x y z hz

end ContiguousCake597.Approximate.HD.HB

namespace ContiguousCake597.Approximate.HD

open HB

theorem baseCol_L (G : LineGraph) :
    (baseCol G).L 0 = 24 * G.V + 5 ∧ (baseCol G).L 1 = 24 * G.V + 5 ∧ (baseCol G).L 2 = 21 := by
  simp [baseCol, baseL]

theorem baseCol_valid (G : LineGraph) : (baseCol G).Valid := by
  refine ⟨fun i => by fin_cases i <;> simp [baseCol, baseL], fun p _ => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    simp only [baseCol, colAt]
    by_cases h2 : p 2 = 0
    · exact ⟨2, h2, fun j _ => Fin.le_last j, by rw [if_pos h2]; rfl⟩
    by_cases h1 : p 1 = 0
    · refine ⟨1, h1, fun j hj => ?_, by rw [if_neg h2, if_pos h1]; rfl⟩
      fin_cases j <;> simp_all
    by_cases h0 : p 0 = 0
    · refine ⟨0, h0, fun j hj => ?_, by rw [if_neg h2, if_neg h1, if_pos h0]; rfl⟩
      fin_cases j <;> simp_all
    · exfalso; fin_cases i <;> simp_all
  · rintro hnz ⟨i, hi⟩
    simp only [baseCol, colAt]
    rw [if_neg (hnz 2), if_neg (hnz 1), if_neg (hnz 0), if_pos]
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

namespace HB

theorem lc_empty (r : Fin 3 → ℕ) : lc emptyTy r = 0 := by
  unfold lc lcore
  split <;> simp [blockCol, Ty.slots, emptyTy, Ty.get]

theorem col_lead_form (G : LineGraph) (L A r q : Fin 3 → ℕ) (hq : ∀ i, q i + 1 = 4 * A i + r i)
    (hr : ∀ i, r i ≤ 4) (hL : ∀ i, q i ≠ L i) :
    colAt G L q = leadCol (typ G (A 0) (A 1) (A 2)) (fun i => decide (A i = 0)) r := by
  have e : ∀ i, (q i = 0 ↔ decide (A i = 0) = true ∧ r i = 1) := fun i => by
    have := hq i; simp only [decide_eq_true_eq]; omega
  unfold leadCol
  by_cases h2 : q 2 = 0
  · rw [if_pos ((e 2).1 h2)]; unfold colAt; rw [if_pos h2]
  by_cases h1 : q 1 = 0
  · rw [if_neg (fun h => h2 ((e 2).2 h)), if_pos ((e 1).1 h1)]; unfold colAt; rw [if_neg h2, if_pos h1]
  by_cases h0 : q 0 = 0
  · rw [if_neg (fun h => h2 ((e 2).2 h)), if_neg (fun h => h1 ((e 1).2 h)), if_pos ((e 0).1 h0)]
    unfold colAt; rw [if_neg h2, if_neg h1, if_pos h0]
  rw [if_neg (fun h => h2 ((e 2).2 h)), if_neg (fun h => h1 ((e 1).2 h)), if_neg (fun h => h0 ((e 0).2 h))]
  apply col_local G L A r q hq hr _ hL
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem col_empty (G : LineGraph) (L A r q : Fin 3 → ℕ) (hq : ∀ i, q i + 1 = 4 * A i + r i)
    (hr : ∀ i, r i ≤ 4) (ht : typ G (A 0) (A 1) (A 2) = emptyTy) :
    (colAt G L q = 3 → q 2 = 0) ∧ (colAt G L q = 2 → q 1 = 0) ∧ (colAt G L q = 1 → q 0 = 0) := by
  unfold colAt
  by_cases h2 : q 2 = 0
  · rw [if_pos h2]; exact ⟨fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [if_neg h2]
  by_cases h1 : q 1 = 0
  · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide)⟩
  rw [if_neg h1]
  by_cases h0 : q 0 = 0
  · rw [if_pos h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h0⟩
  rw [if_neg h0]
  by_cases hl : q 0 = L 0 ∨ q 1 = L 1 ∨ q 2 = L 2
  · rw [if_pos hl]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [if_neg hl]
  have := col_local G L A r q hq hr (fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> omega) (fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> omega)
  unfold colAt at this
  rw [if_neg h2, if_neg h1, if_neg h0, if_neg hl, ht, lc_empty] at this
  rw [this]
  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end HB

theorem baseCol_sound (G : LineGraph) (hV : 0 < G.V) (h0 : G.prv 0 = none) (p : Fin 3 → ℕ)
    (h : (baseCol G).PanCube p) : G.End (((p 0 + 1) / 4 - 1) / 6) := by
  obtain ⟨hlt, hpan⟩ := h
  simp only [baseCol] at hlt hpan
  have hL0 : baseL G 0 = 24 * G.V + 5 := rfl
  have hL1 : baseL G 1 = 24 * G.V + 5 := rfl
  have hL2 : baseL G 2 = 21 := rfl
  have t0 := hlt 0; have t1 := hlt 1; have t2 := hlt 2
  rw [hL0] at t0; rw [hL1] at t1; rw [hL2] at t2
  set A : Fin 3 → ℕ := fun i => (p i + 1) / 4 with hAdef
  set r : Fin 3 → ℕ := fun i => (p i + 1) % 4 with hrdef
  have hpA : ∀ i, p i + 1 = 4 * A i + r i := fun i => by simp only [hAdef, hrdef]; omega
  have hr4 : ∀ i, r i < 4 := fun i => by simp only [hrdef]; omega
  have hq : ∀ (e : Fin 3 → Bool) i, p i + (e i).toNat + 1 = 4 * A i + (r i + (e i).toNat) := by
    intro e i; have := hpA i; omega
  have hre : ∀ (e : Fin 3 → Bool) i, r i + (e i).toNat ≤ 4 := by
    intro e i; have := hr4 i; cases e i <;> simp <;> omega
  have hR := rgood G hV h0 (A 0) (A 1) (A 2)

  by_cases hlead : leadPt (A 0) (A 1) (A 2)
  · exfalso
    have hA7 : A 0 ≤ 1 ∧ A 1 ≤ 1 ∧ A 2 ≤ 1 := by
      rcases hlead with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
    have hLne : ∀ (e : Fin 3 → Bool) i, p i + (e i).toNat ≠ baseL G i := by
      intro e i
      have h1 := hq e i; have h2 := hre e i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hL0, hL1, hL2] at h1 h2 ⊢ <;> omega
    have hpan' : ∀ c : Fin 4, ∃ e : Fin 3 → Bool,
        leadCol (typ G (A 0) (A 1) (A 2)) (fun i => decide (A i = 0)) (fun i => r i + (e i).toNat) = c := by
      intro c
      obtain ⟨e, he⟩ := hpan c
      exact ⟨e, by rw [← col_lead_form G (baseL G) A _ _ (hq e) (hre e) (hLne e)]; exact he⟩
    have hz : ∀ i, decide (A i = 0) = true → 1 ≤ r i := by
      intro i hi; simp only [decide_eq_true_eq] at hi; have := hpA i; omega
    rcases hlead with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [a, b, c, typ_lead0] at hpan'
      have hzm : (fun i => decide (A i = 0)) = b3 true true true := by
        funext i; fin_cases i <;> simp [b3, a, b, c]
      rw [hzm] at hpan'
      exact lead_noPan 0 r hr4 (fun i hi => hz i (by rw [congrFun hzm i]; exact hi)) hpan'
    · rw [a, b, c, typ_lead1] at hpan'
      have hzm : (fun i => decide (A i = 0)) = b3 false true true := by
        funext i; fin_cases i <;> simp [b3, a, b, c]
      rw [hzm] at hpan'
      exact lead_noPan 1 r hr4 (fun i hi => hz i (by rw [congrFun hzm i]; exact hi)) hpan'
    · rw [a, b, c, typ_lead2] at hpan'
      have hzm : (fun i => decide (A i = 0)) = b3 false false true := by
        funext i; fin_cases i <;> simp [b3, a, b, c]
      rw [hzm] at hpan'
      exact lead_noPan 2 r hr4 (fun i hi => hz i (by rw [congrFun hzm i]; exact hi)) hpan'

  by_cases hemp : typ G (A 0) (A 1) (A 2) = emptyTy
  · exfalso
    have hce := fun e => col_empty G (baseL G) A _ _ (hq e) (hre e) hemp
    obtain ⟨e3, h3⟩ := hpan 3
    obtain ⟨e2, h2⟩ := hpan 2
    obtain ⟨e1, h1⟩ := hpan 1
    have z2 := (hce e3).1 h3
    have z1 := (hce e2).2.1 h2
    have z0 := (hce e1).2.2 h1
    have hp0 : p 0 = 0 := by omega
    have hp1 : p 1 = 0 := by omega
    have hp2 : p 2 = 0 := by omega
    have a0 : A 0 = 0 := by simp only [hAdef, hp0]
    have a1 : A 1 = 0 := by simp only [hAdef, hp1]
    have a2 : A 2 = 0 := by simp only [hAdef, hp2]
    exact hlead (Or.inl ⟨a0, a1, a2⟩)

  obtain ⟨b1, b2, b3', b4, b5, b6⟩ := hR.2.1 hemp hlead
  have hLne : ∀ (e : Fin 3 → Bool) i, p i + (e i).toNat ≠ baseL G i := by
    intro e i
    have h1 := hq e i; have h2 := hre e i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hL0, hL1, hL2] at h1 h2 ⊢ <;> omega
  have h1le : ∀ (e : Fin 3 → Bool) i, 1 ≤ p i + (e i).toNat := by
    intro e i
    have h1 := hq e i; have h2 := hre e i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 ⊢ <;> omega
  have hpan' : ∀ c : Fin 4, ∃ e : Fin 3 → Bool,
      lc (typ G (A 0) (A 1) (A 2)) (fun i => r i + (e i).toNat) = c := by
    intro c
    obtain ⟨e, he⟩ := hpan c
    exact ⟨e, by rw [← col_local G (baseL G) A _ _ (hq e) (hre e) (h1le e) (hLne e)]; exact he⟩
  have hdeg : degB (typ G (A 0) (A 1) (A 2)) = 1 := by
    by_contra hd
    exact local_noPan _ hR.1 hd r hr4 hpan'
  obtain ⟨w, hw, -, -, hend⟩ := hR.2.2 hdeg hlead
  have : ((p 0 + 1) / 4 - 1) / 6 = w := by
    have : A 0 = (p 0 + 1) / 4 := rfl
    omega
  rw [this]; exact hend

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (G : LineGraph) (hV : 0 < G.V) (h0 : G.prv 0 = none) (p : Fin 3 → ℕ) (h : (baseCol G).PanCube p) :
    G.End (((p 0 + 1) / 4 - 1) / 6) :=
  baseCol_sound G hV h0 p h
