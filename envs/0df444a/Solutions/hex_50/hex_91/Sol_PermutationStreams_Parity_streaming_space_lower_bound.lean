-- Prove2me | solution 1 for PermutationStreams.Parity.streaming_space_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:40:30.328246+00:00
-- url     : https://prove2.me/submissions/dd40694f-36c1-4762-b0b8-bf15d75fc3f3

import Theorems.hex_a3.hex_5b.Thm_PermutationStreams_Parity_communication_lower_bound
import Definitions.hex_06.hex_e0.Def_PermutationStreams_Parity_StreamingAlgorithm
import Definitions.hex_94.hex_c5.Def_PermutationStreams_Parity_Protocols
import Definitions.hex_43.hex_38.Def_PermutationStreams_Parity_SignProblem

open PermutationStreams.Parity

namespace PSMain

lemma sgnSeq_eq_sign {k : ℕ} (σ : Equiv.Perm (Fin k)) : sgnSeq (⇑σ) = Equiv.Perm.sign σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have h1 : ∏ i, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1) =
      ∏ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2),
        (if σ q.1 < σ q.2 then (1 : ℤˣ) else -1) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j; simp
  rw [h1, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, sgnSeq, inv,
    Finset.filter_filter]
  congr 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, le_of_lt h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_le_of_ne h2 fun h => (ne_of_gt h1) (σ.injective h)⟩

lemma tripleSeq_inj : ∀ t : Fin 3 × Fin 3 × Fin 3, IsPermTriple t →
    Function.Injective (tripleSeq t) := by
  decide

/-- the permutation of `Fin 3` given by a promised triple -/
noncomputable def tri (t : Fin 3 × Fin 3 × Fin 3) (h : IsPermTriple t) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (tripleSeq t) (Finite.injective_iff_bijective.mp (tripleSeq_inj t h))

lemma tri_apply (t : Fin 3 × Fin 3 × Fin 3) (h : IsPermTriple t) (j : Fin 3) :
    tri t h j = tripleSeq t j := rfl

lemma sign_tri (t : Fin 3 × Fin 3 × Fin 3) (h : IsPermTriple t) :
    Equiv.Perm.sign (tri t h) = eps t := by
  rw [← sgnSeq_eq_sign]; rfl

def blockVal {m : ℕ} (x y z : Fin m → Fin 3) (j : ℕ) (i : Fin m) : Fin 3 :=
  if j = 0 then x i else if j = 1 then y i else z i

lemma mod_bound {n k : ℕ} (h : k < 3 * (n / 3)) : k % (n / 3) < n / 3 :=
  Nat.mod_lt _ (by omega)

/-- the value at position `k` of the block stream for input `(x, y, z)`, `m = ⌊n/3⌋` -/
def πv (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (k : Fin n) : Fin n :=
  if h : k.val < 3 * (n / 3) then
    ⟨3 * (k.val % (n / 3)) + (blockVal x y z (k.val / (n / 3)) ⟨k.val % (n / 3), mod_bound h⟩).val,
      by
        have h1 := mod_bound h
        have h2 := (blockVal x y z (k.val / (n / 3)) ⟨k.val % (n / 3), mod_bound h⟩).isLt
        have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
        generalize (blockVal x y z (k.val / (n / 3)) ⟨k.val % (n / 3), mod_bound h⟩).val = b at *
        generalize k.val % (n / 3) = a at *
        generalize n / 3 = c at *
        omega⟩
  else k

noncomputable def Ecast (n : ℕ) : Fin (3 * (n / 3)) ⊕ Fin (n - 3 * (n / 3)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by have := Nat.mul_div_le n 3; omega))

def Bq (m : ℕ) : Fin (3 * m) ≃ Fin m × Fin 3 := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

def Aq (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3))

def core {m : ℕ} (σ : Fin m → Equiv.Perm (Fin 3)) : Equiv.Perm (Fin (3 * m)) :=
  (Bq m).trans ((Equiv.prodCongrRight σ).trans (Aq m))

noncomputable def blockPerm (n : ℕ) (σ : Fin (n / 3) → Equiv.Perm (Fin 3)) : Equiv.Perm (Fin n) :=
  (Ecast n).permCongr (Equiv.sumCongr (core σ) (Equiv.refl _))

lemma core_eq {m : ℕ} (σ : Fin m → Equiv.Perm (Fin 3)) :
    core σ = (Aq m).permCongr (Equiv.prodCongrRight σ) * ((Bq m).trans (Aq m)) := by
  ext k; simp [core, Equiv.Perm.mul_apply, Equiv.permCongr_apply]

lemma sign_blockPerm (n : ℕ) (σ : Fin (n / 3) → Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (blockPerm n σ) =
      (∏ i, Equiv.Perm.sign (σ i)) * Equiv.Perm.sign ((Bq (n / 3)).trans (Aq (n / 3))) := by
  rw [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one,
    core_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]

lemma blockPerm_val (n : ℕ) (σ : Fin (n / 3) → Equiv.Perm (Fin 3)) (k : Fin n)
    (h : k.val < 3 * (n / 3)) :
    (blockPerm n σ k).val = 3 * (k.val % (n / 3)) +
      (σ ⟨k.val % (n / 3), mod_bound h⟩ ⟨k.val / (n / 3), by
        have : 0 < n / 3 := by omega
        exact (Nat.div_lt_iff_lt_mul this).mpr (by linarith)⟩).val := by
  have e : (Ecast n).symm k = Sum.inl ⟨k.val, h⟩ := by
    rw [Equiv.symm_apply_eq]; simp [Ecast]
  simp only [blockPerm, Equiv.permCongr_apply, e, Equiv.sumCongr_apply, Sum.map_inl]
  simp [Ecast, core, Bq, Aq, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring

lemma blockPerm_val_ge (n : ℕ) (σ : Fin (n / 3) → Equiv.Perm (Fin 3)) (k : Fin n)
    (h : ¬ k.val < 3 * (n / 3)) : blockPerm n σ k = k := by
  have hle : 3 * (n / 3) ≤ k.val := by omega
  have e : (Ecast n).symm k = Sum.inr ⟨k.val - 3 * (n / 3), by omega⟩ := by
    rw [Equiv.symm_apply_eq]; simp [Ecast]; ext; simp; omega
  simp only [blockPerm, Equiv.permCongr_apply, e, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply]
  ext; simp [Ecast]; omega

lemma tripleSeq_blockVal {m : ℕ} (x y z : Fin m → Fin 3) (i : Fin m) (j : ℕ) (hj : j < 3) :
    tripleSeq (x i, y i, z i) ⟨j, hj⟩ = blockVal x y z j i := by
  interval_cases j <;> rfl

lemma blockPerm_eq_πv (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (hp : Promised (n / 3) x y z)
    (k : Fin n) : blockPerm n (fun i => tri (x i, y i, z i) (hp i)) k = πv n x y z k := by
  by_cases h : k.val < 3 * (n / 3)
  · ext
    rw [blockPerm_val n _ k h, πv, dif_pos h]
    simp only [tri_apply, tripleSeq_blockVal]
  · rw [blockPerm_val_ge n _ k h, πv, dif_neg h]

lemma sgn_blockPerm (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (hp : Promised (n / 3) x y z) :
    sgn (blockPerm n (fun i => tri (x i, y i, z i) (hp i))) =
      fm (n / 3) x y z * Equiv.Perm.sign ((Bq (n / 3)).trans (Aq (n / 3))) := by
  rw [sgn, sgnSeq_eq_sign, sign_blockPerm]
  congr 1
  simp only [fm, sign_tri]

end PSMain

namespace PSSim

variable {X Y Z O : Type}

def sendA : (b : ℕ) → (X → (Fin b → Bool)) → ((Fin b → Bool) → Protocol3 X Y Z O) →
    Protocol3 X Y Z O
  | 0, _, K => K Fin.elim0
  | b + 1, f, K => .alice (fun x => f x 0)
      (sendA b (fun x => Fin.tail (f x)) (fun v => K (Fin.cons false v)))
      (sendA b (fun x => Fin.tail (f x)) (fun v => K (Fin.cons true v)))

def sendB : (b : ℕ) → (Y → (Fin b → Bool)) → ((Fin b → Bool) → Protocol3 X Y Z O) →
    Protocol3 X Y Z O
  | 0, _, K => K Fin.elim0
  | b + 1, f, K => .bob (fun y => f y 0)
      (sendB b (fun y => Fin.tail (f y)) (fun v => K (Fin.cons false v)))
      (sendB b (fun y => Fin.tail (f y)) (fun v => K (Fin.cons true v)))

def sendC : (b : ℕ) → (Z → (Fin b → Bool)) → ((Fin b → Bool) → Protocol3 X Y Z O) →
    Protocol3 X Y Z O
  | 0, _, K => K Fin.elim0
  | b + 1, f, K => .charlie (fun z => f z 0)
      (sendC b (fun z => Fin.tail (f z)) (fun v => K (Fin.cons false v)))
      (sendC b (fun z => Fin.tail (f z)) (fun v => K (Fin.cons true v)))

lemma elim0_eq (v : Fin 0 → Bool) : v = Fin.elim0 := funext fun i => i.elim0

lemma cons_tail_eq {b : ℕ} (v : Fin (b + 1) → Bool) (t : Bool) (h : v 0 = t) :
    (Fin.cons t (Fin.tail v) : Fin (b + 1) → Bool) = v := by
  subst h; exact Fin.cons_self_tail v

lemma sendA_run (b : ℕ) (f : X → (Fin b → Bool)) (K : (Fin b → Bool) → Protocol3 X Y Z O)
    (x : X) (y : Y) (z : Z) :
    (sendA b f K).run x y z = (K (f x)).run x y z ∧
      (sendA b f K).cost x y z = b + (K (f x)).cost x y z := by
  induction b with
  | zero => simp [sendA, elim0_eq (f x)]
  | succ b ih =>
    cases hfx : f x 0
    · obtain ⟨h1, h2⟩ := ih (fun x => Fin.tail (f x)) (fun v => K (Fin.cons false v))
      simp only [sendA, Protocol3.run, Protocol3.cost, hfx, Bool.false_eq_true, if_false, h1, h2,
        cons_tail_eq (f x) false hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)
    · obtain ⟨h1, h2⟩ := ih (fun x => Fin.tail (f x)) (fun v => K (Fin.cons true v))
      simp only [sendA, Protocol3.run, Protocol3.cost, hfx, if_true, h1, h2,
        cons_tail_eq (f x) true hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)

lemma sendB_run (b : ℕ) (f : Y → (Fin b → Bool)) (K : (Fin b → Bool) → Protocol3 X Y Z O)
    (x : X) (y : Y) (z : Z) :
    (sendB b f K).run x y z = (K (f y)).run x y z ∧
      (sendB b f K).cost x y z = b + (K (f y)).cost x y z := by
  induction b with
  | zero => simp [sendB, elim0_eq (f y)]
  | succ b ih =>
    cases hfx : f y 0
    · obtain ⟨h1, h2⟩ := ih (fun y => Fin.tail (f y)) (fun v => K (Fin.cons false v))
      simp only [sendB, Protocol3.run, Protocol3.cost, hfx, Bool.false_eq_true, if_false, h1, h2,
        cons_tail_eq (f y) false hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)
    · obtain ⟨h1, h2⟩ := ih (fun y => Fin.tail (f y)) (fun v => K (Fin.cons true v))
      simp only [sendB, Protocol3.run, Protocol3.cost, hfx, if_true, h1, h2,
        cons_tail_eq (f y) true hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)

lemma sendC_run (b : ℕ) (f : Z → (Fin b → Bool)) (K : (Fin b → Bool) → Protocol3 X Y Z O)
    (x : X) (y : Y) (z : Z) :
    (sendC b f K).run x y z = (K (f z)).run x y z ∧
      (sendC b f K).cost x y z = b + (K (f z)).cost x y z := by
  induction b with
  | zero => simp [sendC, elim0_eq (f z)]
  | succ b ih =>
    cases hfx : f z 0
    · obtain ⟨h1, h2⟩ := ih (fun z => Fin.tail (f z)) (fun v => K (Fin.cons false v))
      simp only [sendC, Protocol3.run, Protocol3.cost, hfx, Bool.false_eq_true, if_false, h1, h2,
        cons_tail_eq (f z) false hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)
    · obtain ⟨h1, h2⟩ := ih (fun z => Fin.tail (f z)) (fun v => K (Fin.cons true v))
      simp only [sendC, Protocol3.run, Protocol3.cost, hfx, if_true, h1, h2,
        cons_tail_eq (f z) true hfx]
      all_goals first | rfl | omega | (constructor <;> first | trivial | rfl | omega)

section Machine

def LA (n m : ℕ) : List (Fin n) := (List.finRange n).take m
def LB (n m : ℕ) : List (Fin n) := ((List.finRange n).drop m).take m
def LC (n m : ℕ) : List (Fin n) := ((List.finRange n).drop m).drop m

lemma split3 (n m : ℕ) : List.finRange n = LA n m ++ LB n m ++ LC n m := by
  simp only [LA, LB, LC, List.append_assoc, List.take_append_drop]

lemma mem_LA {n m : ℕ} {i : Fin n} (h : i ∈ LA n m) : i.val < m := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [LA, List.length_take, List.length_finRange] at hj
  simp only [LA, List.getElem_take, List.getElem_finRange, Fin.val_cast]
  omega

lemma mem_LB {n m : ℕ} {i : Fin n} (h : i ∈ LB n m) : m ≤ i.val ∧ i.val < m + m := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [LB, List.length_take, List.length_drop, List.length_finRange] at hj
  simp only [LB, List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
  omega

lemma mem_LC {n m : ℕ} {i : Fin n} (h : i ∈ LC n m) : m + m ≤ i.val := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [LC, List.length_drop, List.length_finRange] at hj
  simp only [LC, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
  omega

variable {n p : ℕ} {S : Type} (M : StreamMachine n p S) (m : ℕ)

def segFold (L : List (Fin n)) (k : Fin p) (val : Fin n → Fin n) (σ : S) : S :=
  L.foldl (fun st i => M.step k i st (val i)) σ

lemma pass_split (k : Fin p) (π : Equiv.Perm (Fin n)) (σ : S) :
    M.pass k π σ = segFold M (LC n m) k π (segFold M (LB n m) k π (segFold M (LA n m) k π σ)) := by
  simp only [StreamMachine.pass, segFold]
  rw [split3 n m, List.foldl_append, List.foldl_append]

lemma segFold_congr (L : List (Fin n)) (k : Fin p) (u v : Fin n → Fin n)
    (h : ∀ i ∈ L, u i = v i) (σ : S) : segFold M L k u σ = segFold M L k v σ := by
  unfold segFold
  exact List.foldl_ext _ _ _ fun st i hi => by rw [h i hi]

variable {X Y Z : Type} (s : ℕ) (enc : S → (Fin s → Bool)) (dec : (Fin s → Bool) → S) (c : ℤˣ)
  (valA : X → Fin n → Fin n) (valB : Y → Fin n → Fin n) (valC : Z → Fin n → Fin n)

def simTree : List (Fin p) → S → Protocol3 X Y Z ℤˣ
  | [], σ => .leaf (c * M.out σ)
  | k :: ks, σ =>
    sendA s (fun x => enc (segFold M (LA n m) k (valA x) σ)) fun va =>
    sendB s (fun y => enc (segFold M (LB n m) k (valB y) (dec va))) fun vb =>
    match ks with
    | [] => .charlie (fun z => decide (M.out (segFold M (LC n m) k (valC z) (dec vb)) = 1))
              (.leaf (c * -1)) (.leaf (c * 1))
    | _ :: _ => sendC s (fun z => enc (segFold M (LC n m) k (valC z) (dec vb))) fun vc =>
              simTree ks (dec vc)

lemma unit_cases (u : ℤˣ) : (if u = 1 then (1 : ℤˣ) else -1) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

lemma simTree_run (hdec : ∀ σ, dec (enc σ) = σ) (x : X) (y : Y) (z : Z) :
    ∀ (ks : List (Fin p)) (σ : S), ks ≠ [] →
      (simTree M m s enc dec c valA valB valC ks σ).run x y z =
        c * M.out (ks.foldl (fun st k => segFold M (LC n m) k (valC z)
          (segFold M (LB n m) k (valB y) (segFold M (LA n m) k (valA x) st))) σ) ∧
      (simTree M m s enc dec c valA valB valC ks σ).cost x y z = (3 * ks.length - 1) * s + 1 := by
  intro ks
  induction ks with
  | nil => intro σ h; exact absurd rfl h
  | cons k ks ih =>
    intro σ _
    cases ks with
    | nil =>
      simp only [simTree]
      obtain ⟨hA1, hA2⟩ := sendA_run s (fun x => enc (segFold M (LA n m) k (valA x) σ)) (fun va =>
        sendB s (fun y => enc (segFold M (LB n m) k (valB y) (dec va))) fun vb =>
          (Protocol3.charlie (fun z => decide (M.out (segFold M (LC n m) k (valC z) (dec vb)) = 1))
              (.leaf (c * -1)) (.leaf (c * 1)) : Protocol3 X Y Z ℤˣ)) x y z
      rw [hA1, hA2]
      obtain ⟨hB1, hB2⟩ := sendB_run s
        (fun y => enc (segFold M (LB n m) k (valB y) (dec (enc (segFold M (LA n m) k (valA x) σ)))))
        (fun vb =>
          (Protocol3.charlie (fun z => decide (M.out (segFold M (LC n m) k (valC z) (dec vb)) = 1))
              (.leaf (c * -1)) (.leaf (c * 1)) : Protocol3 X Y Z ℤˣ)) x y z
      rw [hB1, hB2]
      simp only [Protocol3.run, Protocol3.cost, hdec, List.foldl_cons, List.foldl_nil,
        List.length_cons, List.length_nil]
      constructor
      · by_cases h : M.out (segFold M (LC n m) k (valC z)
            (segFold M (LB n m) k (valB y) (segFold M (LA n m) k (valA x) σ))) = 1
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, if_false]
          rcases Int.units_eq_one_or (M.out (segFold M (LC n m) k (valC z)
            (segFold M (LB n m) k (valB y) (segFold M (LA n m) k (valA x) σ)))) with h' | h'
          · exact absurd h' h
          · rw [h']
      · split_ifs <;> omega
    | cons k' ks' =>
      rw [simTree.eq_2]
      dsimp only
      set T : (Fin s → Bool) → Protocol3 X Y Z ℤˣ := fun vc =>
        simTree M m s enc dec c valA valB valC (k' :: ks') (dec vc) with hT
      obtain ⟨hA1, hA2⟩ := sendA_run s (fun x => enc (segFold M (LA n m) k (valA x) σ)) (fun va =>
        sendB s (fun y => enc (segFold M (LB n m) k (valB y) (dec va))) fun vb =>
          sendC s (fun z => enc (segFold M (LC n m) k (valC z) (dec vb))) T) x y z
      rw [hA1, hA2]
      obtain ⟨hB1, hB2⟩ := sendB_run s
        (fun y => enc (segFold M (LB n m) k (valB y) (dec (enc (segFold M (LA n m) k (valA x) σ)))))
        (fun vb => sendC s (fun z => enc (segFold M (LC n m) k (valC z) (dec vb))) T) x y z
      rw [hB1, hB2]
      obtain ⟨hC1, hC2⟩ := sendC_run s
        (fun z => enc (segFold M (LC n m) k (valC z) (dec (enc (segFold M (LB n m) k (valB y)
          (dec (enc (segFold M (LA n m) k (valA x) σ)))))))) T x y z
      rw [hC1, hC2]
      simp only [hT, hdec]
      obtain ⟨h1, h2⟩ := ih (segFold M (LC n m) k (valC z)
          (segFold M (LB n m) k (valB y) (segFold M (LA n m) k (valA x) σ))) (List.cons_ne_nil _ _)
      rw [h1, h2]
      refine ⟨by simp only [List.foldl_cons], ?_⟩
      simp only [List.length_cons]
      have : 3 * (ks'.length + 1 + 1) - 1 = 3 * (ks'.length + 1) - 1 + 3 := by omega
      rw [this]; ring

end Machine

end PSSim

namespace PSMain

lemma dep_A (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (i : Fin n) (h : i.val < n / 3) :
    πv n x y z i = πv n x x x i := by
  have h0 : i.val / (n / 3) = 0 := Nat.div_eq_of_lt h
  unfold πv
  split_ifs with h1
  · ext; simp only [blockVal, h0, if_true]
  · rfl

lemma dep_B (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (i : Fin n) (h1 : n / 3 ≤ i.val)
    (h2 : i.val < n / 3 + n / 3) : πv n x y z i = πv n y y y i := by
  have h0 : i.val / (n / 3) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  unfold πv
  split_ifs with h3
  · ext; simp only [blockVal, h0, if_true, one_ne_zero, if_false]
  · rfl

lemma dep_C (n : ℕ) (x y z : Fin (n / 3) → Fin 3) (i : Fin n) (h1 : n / 3 + n / 3 ≤ i.val) :
    πv n x y z i = πv n z z z i := by
  unfold πv
  split_ifs with h3
  · have h0 : i.val / (n / 3) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    ext; simp only [blockVal, h0, OfNat.ofNat_ne_zero, if_false, OfNat.ofNat_ne_one]
  · rfl

open PSSim

/-- Part 1 of the theorem, for any `α` satisfying the correlation bound of Lemma 4.3. -/
theorem part1 (α : ℝ) (hα : SignCorrelationBound α) (n p s : ℕ) (hp : 1 ≤ p) {S Ω : Type}
    [Fintype S] [Fintype Ω] (A : RandStreamAlg n p S Ω) (hS : Fintype.card S ≤ 2 ^ s)
    (hA : A.ComputesSignWithError (1 / 3)) :
    α * ((n / 3 : ℕ) : ℝ) - Real.logb 2 3 ≤ (3 * (p : ℝ) - 1) * s + 1 := by
  classical
  set m := n / 3 with hm
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := A.weight_sum
    simp at this
  have : Nonempty S := ⟨(A.machine (Classical.arbitrary Ω)).init⟩
  have hcard : Fintype.card S ≤ Fintype.card (Fin s → Bool) := by simpa using hS
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set dec : (Fin s → Bool) → S := Function.invFun e with hdec_def
  have hdec : ∀ σ, dec (e σ) = σ := fun σ => Function.leftInverse_invFun e.injective σ
  set c0 : ℤˣ := Equiv.Perm.sign ((Bq m).trans (Aq m)) with hc0
  let valA : (Fin m → Fin 3) → Fin n → Fin n := fun x => πv n x x x
  let valB : (Fin m → Fin 3) → Fin n → Fin n := fun y => πv n y y y
  let valC : (Fin m → Fin 3) → Fin n → Fin n := fun z => πv n z z z
  let P : PublicCoinProtocol3 Ω (Fin m → Fin 3) (Fin m → Fin 3) (Fin m → Fin 3) ℤˣ :=
    { weight := A.weight
      weight_nonneg := A.weight_nonneg
      weight_sum := A.weight_sum
      tree := fun ω => simTree (A.machine ω) m s e dec c0 valA valB valC (List.finRange p)
        (A.machine ω).init }
  have hne : List.finRange p ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hcost : ∀ ω x y z, Promised m x y z → (P.tree ω).cost x y z ≤ (3 * p - 1) * s + 1 := by
    intro ω x y z _
    have := (simTree_run (A.machine ω) m s e dec c0 valA valB valC hdec x y z (List.finRange p)
      (A.machine ω).init hne).2
    simp only [P, this, List.length_finRange, le_refl]
  have herr : ∀ x y z, Promised m x y z → P.errorProb x y z (fm m x y z) ≤ 1 / 3 := by
    intro x y z hpx
    set π := blockPerm n (fun i => tri (x i, y i, z i) (hpx i)) with hπ
    have hsgn : sgn π = fm m x y z * c0 := sgn_blockPerm n x y z hpx
    have hπv : ∀ k, π k = πv n x y z k := blockPerm_eq_πv n x y z hpx
    have hrun : ∀ ω, (P.tree ω).run x y z = c0 * (A.machine ω).output π := by
      intro ω
      rw [(simTree_run (A.machine ω) m s e dec c0 valA valB valC hdec x y z (List.finRange p)
        (A.machine ω).init hne).1]
      congr 2
      simp only [StreamMachine.finalState]
      congr 1
      funext st k
      rw [pass_split (A.machine ω) m k π st]
      have hA' : ∀ i ∈ LA n m, π i = valA x i := fun i hi => by
        rw [hπv]; exact dep_A n x y z i (mem_LA hi)
      have hB' : ∀ i ∈ LB n m, π i = valB y i := fun i hi => by
        rw [hπv]; exact dep_B n x y z i (mem_LB hi).1 (mem_LB hi).2
      have hC' : ∀ i ∈ LC n m, π i = valC z i := fun i hi => by
        rw [hπv]; exact dep_C n x y z i (mem_LC hi)
      rw [segFold_congr _ _ _ _ _ hA', segFold_congr _ _ _ _ _ hB', segFold_congr _ _ _ _ _ hC']
    have hc2 : c0 * c0 = 1 := by
      rcases Int.units_eq_one_or c0 with h | h <;> rw [h] <;> decide
    have key : P.errorProb x y z (fm m x y z) = A.errorProb π := by
      unfold PublicCoinProtocol3.errorProb RandStreamAlg.errorProb
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hrun ω]
      have : (c0 * (A.machine ω).output π = fm m x y z) ↔ ((A.machine ω).output π = sgn π) := by
        rw [hsgn]
        constructor
        · intro h; rw [← h, mul_comm c0, mul_assoc, hc2, mul_one]
        · intro h; rw [h, mul_comm (fm m x y z), ← mul_assoc, hc2, one_mul]
      simp only [P]
      by_cases h : (A.machine ω).output π = sgn π
      · rw [if_pos (this.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
    rw [key]; exact hA π
  have hclb := communication_lower_bound.2 α hα m (1 / 3) (by norm_num) P ((3 * p - 1) * s + 1)
    hcost herr
  have hlog : Real.logb 2 (1 - 2 * (1 / 3)) = - Real.logb 2 3 := by
    rw [show (1 : ℝ) - 2 * (1 / 3) = (3 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  rw [hlog] at hclb
  have hcast : (((3 * p - 1) * s + 1 : ℕ) : ℝ) = (3 * (p : ℝ) - 1) * s + 1 := by
    have : 1 ≤ 3 * p := by omega
    push_cast [Nat.cast_sub this]
    ring
  rw [hcast] at hclb
  linarith

end PSMain

open PSMain

theorem solution :
    ∃ α : ℝ, 0 < α ∧
      (∀ (n p s : ℕ), 1 ≤ p →
        ∀ {S Ω : Type} [Fintype S] [Fintype Ω] (A : RandStreamAlg n p S Ω),
          Fintype.card S ≤ 2 ^ s → A.ComputesSignWithError (1 / 3) →
          α * ((n / 3 : ℕ) : ℝ) - Real.logb 2 3 ≤ (3 * (p : ℝ) - 1) * s + 1) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n p s : ℕ), n₀ ≤ n → 1 ≤ p →
        ∀ {S Ω : Type} [Fintype S] [Fintype Ω] (A : RandStreamAlg n p S Ω),
          Fintype.card S ≤ 2 ^ s → A.ComputesSignWithError (1 / 3) →
          c * n / p ≤ (s : ℝ) := by
  obtain ⟨α, hα0, hα⟩ := communication_lower_bound.1
  refine ⟨α, hα0, fun n p s hp S Ω _ _ A hS hA => part1 α hα n p s hp A hS hA, ?_⟩
  set L3 := Real.logb 2 3 with hL3
  have hL3pos : 0 < L3 := Real.logb_pos (by norm_num) (by norm_num)
  refine ⟨α / 18, by positivity, ⌈6 / α * (α + L3 + 1)⌉₊, ?_⟩
  intro n p s hn hp S Ω _ _ A hS hA
  have h1 := part1 α hα n p s hp A hS hA
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hfloor : (n : ℝ) - 2 ≤ 3 * ((n / 3 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 3) + 2 := by omega
    have : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hn0 : 6 / α * (α + L3 + 1) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn1 : α + L3 + 1 ≤ α * n / 6 := by
    have := mul_le_mul_of_nonneg_left hn0 (le_of_lt (by positivity : (0 : ℝ) < α / 6))
    rw [← mul_assoc, show α / 6 * (6 / α) = 1 by field_simp, one_mul] at this
    linarith
  rw [div_le_iff₀ (by linarith)]
  have h2 : α * ((n / 3 : ℕ) : ℝ) ≥ α * ((n - 2) / 3) := by
    apply mul_le_mul_of_nonneg_left _ hα0.le; linarith
  have h3 : (3 * (p : ℝ) - 1) * s ≤ 3 * p * s := by nlinarith
  nlinarith
