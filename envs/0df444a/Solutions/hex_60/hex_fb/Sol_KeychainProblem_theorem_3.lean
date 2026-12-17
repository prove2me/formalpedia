-- Prove2me | solution 1 for KeychainProblem.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:11.28767+00:00
-- url     : https://prove2.me/submissions/a0cca3d9-a273-4081-b9dd-d97801fb9983

import Theorems.hex_cc.hex_4d.Thm_KeychainProblem_padded_matrix_encoder
import Theorems.hex_fc.hex_04.Thm_KeychainProblem_padded_triangle
import Theorems.hex_28.hex_d4.Thm_KeychainProblem_observation_9
import Theorems.hex_19.hex_25.Thm_KeychainProblem_lemma_4
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

private theorem read_bits (a b u v : List Bool) :
    a.flatMap (fun x => [true,x]) ++ false :: u =
    b.flatMap (fun x => [true,x]) ++ false :: v → a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and]
      rintro ⟨rfl, h⟩
      exact ⟨⟨rfl,(ih _ h).1⟩,(ih _ h).2⟩

private theorem unbits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp [Nat.bits_append_bit _ _ hn,ih]

private theorem read_nat (a b : ℕ) (u v : List Bool) :
    encNat a ++ u = encNat b ++ v → a = b ∧ u = v := by
  intro h
  have h' := read_bits a.bits b.bits u v (by simpa [encNat,List.append_assoc] using h)
  exact ⟨by rw [← unbits a, h'.1, unbits], h'.2⟩

private theorem enc_list (l : List Code) :
    (Code.list l).enc = true :: (encNat l.length ++ l.flatMap Code.enc) := by
  rw [Code.enc]
  simp [List.flatMap_def]

private theorem read_seq {α : Type} (enc : α → List Bool)
    (hf : ∀ a b u v, enc a ++ u = enc b ++ v → a = b ∧ u = v)
    (a b : List α) (u v : List Bool) (hl : a.length = b.length)
    (h : a.flatMap enc ++ u = b.flatMap enc ++ v) : a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,ht⟩ := hf _ _ _ _ h
      obtain ⟨rfl,rfl⟩ := ih b (by simpa using hl) ht
      exact ⟨rfl,rfl⟩

private theorem read_bool (a b : Bool) (u v : List Bool) :
    (boolCode a).enc ++ u = (boolCode b).enc ++ v → a = b ∧ u = v := by
  cases a <;> cases b <;> simp [boolCode,Code.enc,encNat,Nat.zero_bits,Nat.one_bits]

private theorem read_bundle {n : ℕ} (a b : Finset (Fin n)) (u v : List Bool)
    (h : (setCode a).enc ++ u = (setCode b).enc ++ v) : a = b ∧ u = v := by
  let bits (S : Finset (Fin n)) := List.ofFn (fun k : Fin n => decide (k ∈ S))
  have form (S : Finset (Fin n)) : (setCode S).enc =
      true :: (encNat n ++ (bits S).flatMap (fun b => (boolCode b).enc)) := by
    simp [setCode,enc_list,bits, ← List.flatMap_map, Function.comp_def]
  simp only [form,List.cons_append,List.cons.injEq,true_and,List.append_assoc,
    List.append_cancel_left_eq] at h
  obtain ⟨hh,hu⟩ := read_seq _ read_bool (bits a) (bits b) u v (by simp [bits]) h
  refine ⟨?_,hu⟩
  ext k
  have hb : decide (k ∈ a) = decide (k ∈ b) := congrFun (List.ofFn_inj.mp hh) k
  simpa using hb

private theorem kos_uniform_code_inj {n N : ℕ} (C : Fin n → Finset (Fin n)) (D : Fin N → Finset (Fin N))
    (eqn : (KOSInstQ.mk n n C (fun _ => 1 / (n : ℚ))).code.enc =
      (KOSInstQ.mk N N D (fun _ => 1 / (N : ℚ))).code.enc) : ∃ e : n = N, e ▸ C = D := by
  simp only [KOSInstQ.code,enc_list,List.length_cons,List.length_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.cons.injEq,true_and,List.append_cancel_left_eq] at eqn
  have hu (a : ℕ) : (unary a).enc =
      true :: (encNat a ++ (List.replicate a (Code.nat 0)).flatMap Code.enc) := by
    simp [unary,enc_list]
  simp only [hu,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eqn
  obtain ⟨rfl,hr⟩ := read_nat _ _ _ _ eqn
  simp only [List.append_cancel_left_eq,List.cons.injEq,true_and] at hr
  simp only [List.length_ofFn,List.append_cancel_left_eq] at hr
  have form (F : Fin n → Finset (Fin n)) :
      (List.ofFn (fun j => setCode (F j))).flatMap Code.enc =
      (List.ofFn F).flatMap (fun S => (setCode S).enc) := by
    simp [← List.flatMap_map, Function.comp_def]
  simp only [form] at hr
  have hh := read_seq _ (@read_bundle n) (List.ofFn C) (List.ofFn D) _ _ (by simp) hr
  exact ⟨rfl,List.ofFn_inj.mp hh.1⟩

end KeychainProblem

open KeychainProblem

theorem solution : CookPvsNP.PolyReducible dfbpLang kosUniformLang := by
  obtain ⟨f, htime, hf, hbad⟩ := padded_matrix_encoder
  refine ⟨f, htime, fun x => ?_⟩
  by_cases good : ∃ (n : ℕ) (M : Fin n → Fin n → Bool), x = (sqMatCode M).enc
  · constructor
    · rintro ⟨n,M,rfl,hM⟩
      obtain ⟨C,hr,hc,hb,henc⟩ := hf n M
      have hn : ∀ j, (C j).Nonempty := fun j => ⟨0, of_decide_eq_true (hr j)⟩
      have h := (padded_triangle _ M _ hr hc hb).mp hM
      obtain ⟨π,hπ,he⟩ := (lemma_4 _ (Nat.zero_lt_succ _) C hn).mpr h
      exact ⟨_,C,henc,Nat.zero_lt_succ _,hn,π,hπ,le_of_eq he.symm⟩
    · obtain ⟨n,M,rfl⟩ := good
      rintro ⟨N,D,hd,hN,hD,π,hπ,hle⟩
      obtain ⟨C,hr,hc,hb,henc⟩ := hf n M
      obtain ⟨rfl,rfl⟩ := kos_uniform_code_inj C D (henc.symm.trans hd)
      have he := le_antisymm (observation_9 _ hN C hD π hπ) hle
      have h := (lemma_4 _ hN C hD).mp ⟨π,hπ,he⟩
      exact ⟨n,M,rfl,(padded_triangle _ M _ hr hc hb).mpr h⟩
  · rw [hbad x good]
    constructor
    · rintro ⟨n,M,he,_⟩
      exact (good ⟨n,M,he⟩).elim
    · rintro ⟨N,C,he,_⟩
      simp [KOSInstQ.code,Code.enc] at he
