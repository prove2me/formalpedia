-- Prove2me | solution 1 for QuantumXY.Refined.Cert.Cover.fast
-- status  : ACCEPTED   (prove)
-- author  : @alingalatan
-- created : 2026-12-18T19:59:41.497403+00:00
-- url     : https://prove2.me/submissions/ee4f6269-43d7-4408-a6ce-8cc8d83247ad

import Definitions.hex_1b.hex_5d.Def_QuantumXYFastCheck

namespace QuantumXY.Refined.Cert
noncomputable section

theorem maxF_eq (a b : Nat) : maxF a b = max a b := by
  change a + (b - a) = max a b
  omega

theorem minF_eq (a b : Nat) : minF a b = min a b := by
  change a - (a - b) = min a b
  omega

theorem forceN_eq {α : Type} (x : Nat) (k : Nat → α) : forceN x k = k x := rfl

theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.mpr (by simp)

theorem ble_succ_eq_decide (a b : Nat) : Nat.ble (Nat.succ a) b = decide (a < b) :=
  ble_eq_decide _ _

theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp)

theorem sel_decide {α : Type} (p : Prop) [Decidable p] (t e : α) :
    sel (decide p) t e = if p then t else e := by
  by_cases h : p <;> simp [sel, h]

theorem creditLoF_eq (l h : Nat) : creditLoF l h = creditLo l h := by
  simp only [creditLoF, minF_eq]
  rfl

private theorem debtAtF_eq (a b q : Nat) : debtAtF a b q = debtAt a b q := by
  have h : U*cDen a b + cMinus a b + 15842000000000000*q =
      U*cDen a b + 15842000000*q*U + cMinus a b := by
    simp only [U]
    omega
  change 1 + (U*cDen a b + cMinus a b + 15842000000000000*q - cPlus a b) / cDen a b = _
  rw [h]
  rfl

theorem debtHiF_eq (l h q : Nat) : debtHiF l h q = debtHi l h q := by
  simp only [debtHiF, maxF_eq, debtAtF_eq]
  rfl

theorem capF_eq (l h t : Nat) : capF l h t = cap l h t := by
  simp only [capF, maxF_eq, minF_eq]
  rfl

theorem phF_eq (l h : Nat) : phF l h = ph l h := by
  simp only [phF, maxF_eq]
  rfl

private theorem positiveF_eq (a b : Nat) : positiveF a b = positive a b := by
  simp only [positiveF, positiveAtF, maxF_eq, minF_eq]
  rfl

theorem exF_eq (l h : Nat) : exF l h = ex l h := by
  simp only [exF, ble_eq_decide, sel_decide, minF_eq, positiveF_eq]
  rfl

theorem bonusF_eq (l h k : Nat) : bonusF l h k = bonus l h k := by
  simp only [bonusF, maxF_eq]
  rfl

private theorem cPosF_eq (k yh u : Nat) : cPosF k yh u = cPos k yh u := by
  simp only [cPosF, ble_eq_decide, sel_decide]
  rfl

private theorem cNegF_eq (k yh a : Nat) : cNegF k yh a = cNeg k yh a := by
  simp only [cNegF, ble_eq_decide, sel_decide]
  rfl

theorem gainF_eq (p l u a yh w b vh k : Nat) :
    gainF p l u a yh w b vh k = gain p l u a yh w b vh k := by
  have body : gainAtF p l u a yh w b vh k =
      (20000000*k*dk k*p +
        2*k*k*(10000*dk k*(cNeg k yh a + cNeg k vh b) + slk k * l + 20000*U*k*k) -
        2*k*k*(10000*dk k*(cPos k yh u + cPos k vh w) + 20000*dk k*U)) / (10000*dk k*dk k) := by
    simp only [gainAtF, cPosF_eq, cNegF_eq]
    rfl
  simp only [gainF, gain, body, beq_eq_decide, ble_eq_decide, sel_decide]
  by_cases hu : u = 0
  · rw [if_pos hu, if_pos (by simp [hu])]
  by_cases hw : w = 0
  · rw [if_neg hu, if_pos hw, if_pos (by simp [hw])]
  by_cases hk : k = 0
  · rw [if_neg hu, if_neg hw, if_pos hk, if_pos (by simp [hk])]
  by_cases hl : 270 ≤ k
  · have h : 269 < k := hl
    rw [if_neg hu, if_neg hw, if_neg hk, if_pos hl, if_pos (by simp [h])]
  · have h : k ≤ 269 := by omega
    rw [if_neg hu, if_neg hw, if_neg hk, if_neg hl, if_neg (by simp [hu, hw, hk, h])]
    rfl

theorem specLoF_eq (sc : Nat) : specLoF sc = specLo sc := rfl

theorem tiltLoF_eq (i j k u w : Nat) : tiltLoF i j k u w = tiltLo i j k u w := by
  simp only [tiltLoF, minF_eq]
  rfl

theorem cutLoF_eq (p sc : Nat) : cutLoF p sc = cutLo p sc := rfl

theorem clearsF_eq (u a d x X f n l u' a' d' x' X' f' n' l' D W S Z : Nat) :
    clearsF u a d x X f n l u' a' d' x' X' f' n' l' D W S Z =
      clearsBox ⟨u,a,d,x,X,f,n,l⟩ ⟨u',a',d',x',X',f',n',l'⟩ D W S Z := by
  simp only [clearsF, clearsT, tPos, tNeg, tCost, tUp, tDn, tLeast, tMost, tBonus, tCap, tCapAt,
    tRisk, clearsBox, Tile.pos, Tile.neg, Tile.cost, Tile.up, Tile.dn, Tile.least, Tile.most,
    Tile.bonus, Tile.capBonus, Tile.risk, band_eq, ble_eq_decide, sel_decide, Bool.and_assoc]
  rfl

private def Box.u (b : Box) := max b.ql b.rl

private def Box.a (b : Box) := min b.qh (min (cap b.yl b.yh b.th) (limit (b.yh*b.vh) b.rl))

private def Box.d (b : Box) := min b.rh
  (min b.a (min (cap b.vl b.vh b.th) (limit (b.yh*b.vh) b.u)))

private def Box.owed (b : Box) := (debtHi b.yl b.yh b.a + debtHi b.vl b.vh b.d - 2004000)*U

private def Box.value (b : Box) (k : Nat) :=
  if k = 511 ∧ 1300000 ≤ b.tl ∧ 400000 ≤ b.u ∧ b.vh ≤ 50000 then 100000
  else gain (ph b.tl b.th + bonus b.tl b.th k) b.tl b.u b.a b.yh b.rl b.d b.vh k

private def Box.cut (b : Box) (k : Nat) := cutLo (tiltLo b.th b.yl b.vl b.u b.rl) (b.value k)

private def Box.cash (b : Box) (k : Nat) := U*ex b.tl b.th + b.cut k

private def Box.due (b : Box) (k : Nat) := b.owed - b.cut k

private def Box.reserve (b : Box) := (creditLo b.yl b.yh + creditLo b.vl b.vh)*U

private def Box.first (b : Box) (code : Nat) :=
  tile b.u b.a b.yl b.yh ((code >>> 12)%2097152) ((code >>> 54)%1048576)

private def Box.second (b : Box) (code : Nat) :=
  tile b.rl b.d b.vl b.vh ((code >>> 33)%2097152) ((code >>> 74)%1048576)

/-- The test of a leaf in terms of these quantities, by unfolding. -/
private theorem leaf_box (b : Box) (code : Nat) : leaf b code =
    (decide (b.yh ≤ U) && decide (b.vh ≤ U) && decide (b.th ≤ 2*U) &&
    (decide (b.a < b.u) || decide (b.d < b.rl) || decide (b.yh*b.vh < b.u*b.rl) ||
      if code % 8 = 2 then
        clearsBox (b.first code) (b.second code)
          (b.due (if code % 8 = 0 then 0 else (code >>> 3) % 512))
          (b.cash (if code % 8 = 0 then 0 else (code >>> 3) % 512))
          (specLo (b.value (if code % 8 = 0 then 0 else (code >>> 3) % 512))) b.reserve
      else decide (b.due (if code % 8 = 0 then 0 else (code >>> 3) % 512) ≤
        b.cash (if code % 8 = 0 then 0 else (code >>> 3) % 512)))) := by rfl

theorem limitF_eq (m x : Nat) : limitF m x = limit m x := by
  cases x <;> simp [limitF, limit]
  rfl

theorem evenF_eq (f a b : Nat) : evenF f a b = if f % 2 = 0 then a else b := by
  unfold evenF
  change Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) (f % 2) = _
  rcases Nat.mod_two_eq_zero_or_one f with h | h <;> rw [h] <;> rfl

private theorem valueF_eq (b : Box) (k : Nat) :
    valueF b.tl b.th b.u b.a b.yh b.rl b.d b.vh k = b.value k := by
  simp only [valueF, Box.value, beq_eq_decide, ble_eq_decide, sel_decide, gainF_eq, phF_eq,
    bonusF_eq]
  by_cases h1 : k = 511 <;> by_cases h2 : 1300000 ≤ b.tl <;> by_cases h3 : 400000 ≤ b.u <;>
    by_cases h4 : b.vh ≤ 50000 <;> simp [h1, h2, h3, h4]

private theorem cutF_eq (b : Box) (k : Nat) :
    cutF b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d k = b.cut k := by
  simp only [cutF, Box.cut, valueF_eq, cutLoF_eq, tiltLoF_eq]

private theorem owedF_eq (b : Box) : owedF b.yl b.yh b.vl b.vh b.a b.d = b.owed := by
  simp only [owedF, debtHiF_eq]
  rfl

private theorem plainF_eq (b : Box) (k : Nat) :
    plainF b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d k = decide (b.due k ≤ b.cash k) := by
  simp only [plainF, cutF_eq, owedF_eq, exF_eq, ble_eq_decide]
  rfl

private theorem tripletF_eq (b : Box) (code k : Nat) :
    tripletF b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code k =
      clearsBox (b.first code) (b.second code) (b.due k) (b.cash k) (specLo (b.value k))
        b.reserve := by
  unfold tripletF
  rw [forceN_eq, forceN_eq, forceN_eq, forceN_eq]
  simp only [witnessF, clearsF_eq, evenF_eq, cutF_eq, owedF_eq, exF_eq, valueF_eq, specLoF_eq,
    creditLoF_eq]
  rfl

private theorem tailF_eq (b : Box) (code : Nat) :
    tailF b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code =
      if code % 8 = 2 then
        clearsBox (b.first code) (b.second code)
          (b.due (if code % 8 = 0 then 0 else (code >>> 3) % 512))
          (b.cash (if code % 8 = 0 then 0 else (code >>> 3) % 512))
          (specLo (b.value (if code % 8 = 0 then 0 else (code >>> 3) % 512))) b.reserve
      else decide (b.due (if code % 8 = 0 then 0 else (code >>> 3) % 512) ≤
        b.cash (if code % 8 = 0 then 0 else (code >>> 3) % 512)) := by
  have hc : code % 8 = 0 ∨ code % 8 = 1 ∨ code % 8 = 2 ∨ code % 8 = (code % 8 - 3) + 3 := by
    omega
  obtain h | h | h | h := hc
  all_goals
    have h' : Nat.mod code 8 = _ := h
    unfold tailF
    rw [h', h]
  · change plainZero b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code = _
    rw [if_neg (show ¬ (0 : Nat) = 2 by decide), if_pos (show (0 : Nat) = 0 from rfl)]
    exact plainF_eq b 0
  · change plainAt b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code = _
    rw [if_neg (show ¬ (1 : Nat) = 2 by decide), if_neg (show ¬ (1 : Nat) = 0 by decide)]
    unfold plainAt
    rw [forceN_eq, plainF_eq]
    rfl
  · change tripletAt b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code = _
    rw [if_pos (show (2 : Nat) = 2 from rfl), if_neg (show ¬ (2 : Nat) = 0 by decide)]
    unfold tripletAt
    rw [forceN_eq, tripletF_eq]
    rfl
  · change plainAt b.tl b.th b.yl b.yh b.vl b.vh b.u b.a b.rl b.d code = _
    rw [if_neg (show ¬ code % 8 - 3 + 3 = 2 by omega),
      if_neg (show ¬ code % 8 - 3 + 3 = 0 by omega)]
    unfold plainAt
    rw [forceN_eq, plainF_eq]
    rfl

theorem leafF_eq (b : Box) (code : Nat) :
    leafF b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh code = leaf b code := by
  have hu : maxF b.ql b.rl = b.u := maxF_eq _ _
  have ha : minF b.qh (minF (capF b.yl b.yh b.th) (limitF (Nat.mul b.yh b.vh) b.rl)) = b.a := by
    simp only [minF_eq, capF_eq, limitF_eq]
    rfl
  have hd : minF b.rh (minF b.a (minF (capF b.vl b.vh b.th) (limitF (Nat.mul b.yh b.vh) b.u))) =
      b.d := by
    simp only [minF_eq, capF_eq, limitF_eq]
    rfl
  unfold leafF
  rw [forceN_eq, hu, forceN_eq, ha, forceN_eq, hd]
  simp only [narrowF, tailF_eq, band_eq, bor_eq, ble_eq_decide, leaf_box, Bool.and_assoc,
    Bool.or_assoc]
  rfl

private theorem nodeF_leaf (ih : Walk) (b : Box) {w : Nat} (h : w % 8 < 3) :
    nodeF ih b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh w = leaf b w := by
  rw [← leafF_eq]
  obtain h | h | h : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 := by omega
  all_goals
    have h' : Nat.mod w 8 = _ := h
    unfold nodeF
    rw [h']
    rfl

private theorem nodeF_split (ih : Walk) (tl th yl yh vl vh ql qh rl rh : Nat) {w i : Nat} (h : w % 8 = i + 3) :
    nodeF ih tl th yl yh vl vh ql qh rl rh w = splitF i ih tl th yl yh vl vh ql qh rl rh w := by
  have h' : Nat.mod w 8 = i + 3 := h
  unfold nodeF
  rw [h']

private theorem and_congr2 {a b c d : Bool} (h1 : a = c) (h2 : b = d) :
    (a && b) = (c && d) := by rw [h1, h2]

private def runWalk (f : Walk) (b : Box) (w : Nat) : Bool :=
  f b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh w

private theorem splitF_eq (f : Walk) (b : Box) (w : Nat) (i : Nat) (hi : i ≤ 4) :
    splitF i f b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh w =
      (runWalk f (leftBox b (i+3) (w >>> 3 % 2097152)) (w >>> 40) &&
      runWalk f (rightBox b (i+3) (w >>> 3 % 2097152)) (w >>> (40 + w >>> 24 % 65536))) := by
  unfold splitF
  rw [forceN_eq]
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals exact band_eq _ _

private theorem check_step (n : Nat) (b : Box) (w : Nat) :
    check (n+1) b w = if w % 8 < 3 then leaf b w else
        (check n (leftBox b (w % 8) (w >>> 3 % 2097152)) (w >>> 40) &&
          check n (rightBox b (w % 8) (w >>> 3 % 2097152)) (w >>> (40 + w >>> 24 % 65536))) := rfl

theorem checkF_eq (n : Nat) (b : Box) (w : Nat) :
    checkF n b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh w = check n b w := by
  induction n generalizing b w with
  | zero => rfl
  | succ n ih =>
    change nodeF (checkF n) b.tl b.th b.yl b.yh b.vl b.vh b.ql b.qh b.rl b.rh w = _
    rw [check_step]
    by_cases h : w % 8 < 3
    · rw [if_pos h]
      exact nodeF_leaf _ _ h
    have hw := Nat.mod_lt w (by decide : 0 < 8)
    obtain ⟨i, h3, hi⟩ : ∃ i : Nat, w % 8 = i + 3 ∧ i ≤ 4 :=
      ⟨w % 8 - 3, by omega, by omega⟩
    rw [if_neg h, nodeF_split _ _ _ _ _ _ _ _ _ _ _ h3, splitF_eq _ _ _ _ hi, h3]
    exact and_congr2 (ih _ _) (ih _ _)

theorem checkFast_eq (n : Nat) (b : Box) (w : Nat) : checkFast n b w = check n b w :=
  checkF_eq n b w

end
end QuantumXY.Refined.Cert

open QuantumXY.Refined.Cert

theorem solution {b : Box} (n w : Nat) (h : checkFast n b w = true) : Cover b :=
  Cover.verified n w (checkFast_eq n b w ▸ h)
