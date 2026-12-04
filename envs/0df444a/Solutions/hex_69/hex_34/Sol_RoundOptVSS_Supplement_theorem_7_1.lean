-- Prove2me | solution 1 for RoundOptVSS.Supplement.theorem_7_1
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:40:39.867321+00:00
-- url     : https://prove2.me/submissions/d5570061-29be-4f6c-a90c-160dc173e419

import Mathlib
import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_5c.hex_eb.Def_RoundOptVSS_Supplement_WSSProtocol

open scoped ENNReal

namespace RoundOptVSS.Supplement.Dis71

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔼 : Type}

/-- A value is determined by its integer and field streams (the layout is a prefix code). -/
theorem mval_prefix : ∀ (a b : MVal 𝔼) (r1 r2 : List ℤ) (s1 s2 : List 𝔼),
    a.ints ++ r1 = b.ints ++ r2 → a.flds ++ s1 = b.flds ++ s2 → a = b ∧ r1 = r2 ∧ s1 = s2 := by
  intro a
  induction a with
  | int z =>
    intro b r1 r2 s1 s2 h1 h2
    cases b <;> simp [MVal.ints, MVal.flds] at h1 h2 ⊢
    exact ⟨h1.1, h1.2, h2⟩
  | fld x =>
    intro b r1 r2 s1 s2 h1 h2
    cases b <;> simp [MVal.ints, MVal.flds] at h1 h2 ⊢
    exact ⟨h2.1, h1, h2.2⟩
  | nil =>
    intro b r1 r2 s1 s2 h1 h2
    cases b <;> simp [MVal.ints, MVal.flds] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | cons x y ihx ihy =>
    intro b r1 r2 s1 s2 h1 h2
    cases b with
    | int z => simp [MVal.ints] at h1
    | fld z => simp [MVal.ints] at h1
    | nil => simp [MVal.ints] at h1
    | cons u v =>
      simp [MVal.ints, MVal.flds, List.append_assoc] at h1 h2
      obtain ⟨e1, h1', h2'⟩ := ihx u _ _ _ _ h1 h2
      obtain ⟨e2, h1'', h2''⟩ := ihy v _ _ _ _ h1' h2'
      exact ⟨by rw [e1, e2], h1'', h2''⟩

theorem mval_ext (a b : MVal 𝔼) (h1 : a.ints = b.ints) (h2 : a.flds = b.flds) : a = b :=
  (mval_prefix a b [] [] [] [] (by simp [h1]) (by simp [h2])).1

theorem ofList_inj : ∀ (a b : List (MVal 𝔼)), MVal.ofList a = MVal.ofList b → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [MVal.ofList] at h ⊢
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [MVal.ofList] at h
    | cons y ys =>
      simp only [MVal.ofList, MVal.cons.injEq] at h
      rw [h.1, ih ys h.2]

section Machine

variable (𝔽 : Type) [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem mrun_halted (prog : Program) : ∀ (s t : ℕ) (m : MState 𝔼),
    ((mrun 𝔽 prog s m).instr prog).isHalt = true → mrun 𝔽 prog (s + t) m = mrun 𝔽 prog s m := by
  intro s
  induction s with
  | zero =>
    intro t m h
    cases t with
    | zero => rfl
    | succ t =>
      simp only [mrun] at h
      rw [Nat.zero_add]
      simp [mrun, h]
  | succ s ih =>
    intro t m h
    rw [Nat.add_right_comm]
    by_cases hm : (m.instr prog).isHalt = true
    · simp [mrun, hm]
    · simp only [mrun, hm] at h ⊢
      exact ih t _ h

theorem runsWithin_unique (prog : Program) (v w w' : MVal 𝔼) (B B' : ℕ)
    (h : RunsWithin 𝔽 prog v w B) (h' : RunsWithin 𝔽 prog v w' B') : w = w' := by
  obtain ⟨s, _, hs, hi, hf⟩ := h
  obtain ⟨s', _, hs', hi', hf'⟩ := h'
  have key : mrun 𝔽 prog s (minit v) = mrun 𝔽 prog s' (minit v) := by
    have a := mrun_halted 𝔽 prog s s' (minit v) hs
    have b := mrun_halted 𝔽 prog s' s (minit v) hs'
    rw [← a, ← b, Nat.add_comm]
  rw [key] at hi hf
  exact mval_ext w w' (hi.trans hi'.symm) (hf.trans hf'.symm)

end Machine

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F2 := ZMod 2

def cfg : (P : Params) → WSSCfg F2 P := fun _ => ⟨fun _ => 0, 1, fun _ => 1⟩

def P0 : Params := ⟨2, 0, 0, 1, 0⟩

theorem P0_valid : P0.Valid := by unfold Params.Valid P0; decide

theorem P0_adm : CfgAdm cfg P0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show 1 ≤ 1; exact le_refl 1
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · intro _ _; rfl
  · simp only [ICParams.A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨one_ne_zero, fun _ => one_ne_zero⟩
  · intro i _; exact one_ne_zero
  · intro i j hi hj _
    change Fin 2 at i j
    change i ≠ (0 : Fin 2) at hi
    change j ≠ (0 : Fin 2) at hj
    show i = j
    omega

/-- The two views: the same layout, but the coins are tagged `.e` in one and `.f` in the other. -/
def stE (K : ℕ) : WView F2 F2 := ⟨none, [List.replicate K (.e 1)], [], []⟩
def stF (K : ℕ) : WView F2 F2 := ⟨none, [List.replicate K (.f 1)], [], []⟩

theorem lay_eq (K : ℕ) : layView (stE K) = layView (stF K) := by
  have : (List.replicate K (.e 1 : WCoin F2 F2)).map layCoin
      = (List.replicate K (.f 1 : WCoin F2 F2)).map (layCoin (𝔽 := F2) (𝔼 := F2)) := by
    simp [layCoin]
  simp only [layView, stE, stF, layList, List.map_cons, List.map_nil, this]

theorem layItem_key (it : Item F2 F2) (L : LCode) (k : F2 × F2 × F2)
    (h : layItem it = layItem (.key L k : Item F2 F2)) : it = .key L k := by
  cases it <;> simp [layItem, MVal.ofList, layNat] at h
  case key L' k' =>
    obtain ⟨hL, h1, h2, h3⟩ := h
    have : L' = L := by
      simp [layCode, MVal.ofList, layNat] at hL
      exact Prod.ext hL.1 (Prod.ext hL.2.1 hL.2.2)
    rw [this]
    congr 1
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- The label `W_{1,0}`: sent by the dealer to party `1`. -/
def L1 : Label 2 0 := .W 1 0

theorem L1_mem : L1 ∈ allLabels 2 0 := by
  unfold allLabels L1
  apply List.mem_append_left
  rw [List.mem_flatMap]
  exact ⟨1, List.mem_finRange _, List.mem_map.2 ⟨0, List.mem_finRange _, rfl⟩⟩

theorem getD_replicate_lt {α : Type} (K n : ℕ) (a d : α) (h : n < K) :
    (List.replicate K a).getD n d = a := by
  simp [List.getD_eq_getElem?_getD, h]

end RoundOptVSS.Supplement.Dis71

open RoundOptVSS RoundOptVSS.Supplement RoundOptVSS.Supplement.Dis71 in
theorem solution : ¬ (∃ (p : Polynomial ℕ) (codes : Codes),
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (cfg : (P : Params) → WSSCfg 𝔽 P),
        IsBTDOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) ∧
        (∀ P : Params, (wssScheme (𝔼 := 𝔼) cfg).ℓ P = mWS P.n) ∧
        IsKeyUniformWSSOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) (epsWSS cfg) ∧
        Computation 𝔽 (CfgAdm cfg) (wssLayout (𝔼 := 𝔼) cfg) (wssScheme (𝔼 := 𝔼) cfg).prot
          (fun P => P.n + P.h) p codes ∧
        Communication (CfgAdm cfg) (wssLayout (𝔼 := 𝔼) cfg) (wssScheme (𝔼 := 𝔼) cfg).prot
          (fun P => P.n + P.h) p) := by
  rintro ⟨p, codes, H⟩
  obtain ⟨_, _, _, hcomp, _⟩ := H F2 F2 cfg
  have hsend := (hcomp P0 P0_valid P0_adm).2.2.2.1
  set K := offIC P0 L1 + 2 * (dlt P0 + 1) + 2 with hK
  have hE := hsend (0 : Fin 2) 0 (stE K) []
  have hF := hsend (0 : Fin 2) 0 (stF K) []
  have hin : sendIn (wssLayout (𝔼 := F2) cfg) P0 (0 : Fin 2) 0 (stE K) []
      = sendIn (wssLayout (𝔼 := F2) cfg) P0 (0 : Fin 2) 0 (stF K) [] := by
    simp only [sendIn, wssLayout, lay_eq]
  rw [hin] at hE
  have hout := runsWithin_unique F2 _ _ _ _ _ _ hE hF
  -- compare the private message to party 1
  let vE : WView F2 F2 := { stE K with coins := (stE K).coins ++ [decodeCoins P0 (cfg P0).ic 0 []] }
  let vF : WView F2 F2 := { stF K with coins := (stF K).coins ++ [decodeCoins P0 (cfg P0).ic 0 []] }
  have hmsg : (r0Priv P0 (cfg P0) vE (0 : Fin 2) (1 : Fin 2)).map layItem
      = (r0Priv P0 (cfg P0) vF (0 : Fin 2) (1 : Fin 2)).map layItem := by
    have h1 := ofList_inj _ _ hout
    simp only [List.cons.injEq] at h1
    have h2 := h1.1
    unfold layFin at h2
    have h3 := ofList_inj _ _ h2
    have h4 := congrFun (List.ofFn_injective h3) (1 : Fin 2)
    exact ofList_inj _ _ h4
  -- the key item of label `W_{1,0}` for party 1
  have hα : ∀ w : WView F2 F2, ∀ x : WCoin F2 F2, w.coinsAt 0 = List.replicate K x →
      icAlpha P0 w L1 (1 : Fin 2) = (match x with | .f y => y | .e _ => 0) := by
    intro w x hw
    unfold icAlpha cf
    rw [hw, getD_replicate_lt]
    · cases x <;> rfl
    · show offIC P0 L1 + 2 * (dlt P0 + 1) + 1 < K
      omega
  have hmemF : Item.key (labelCode L1)
      (senderKey (icAlpha P0 vF L1 (1 : Fin 2)) (icF P0 (cfg P0) vF L1) (icG P0 vF L1))
      ∈ r0Priv P0 (cfg P0) vF (0 : Fin 2) (1 : Fin 2) := by
    unfold r0Priv
    rw [List.mem_flatMap]
    refine ⟨L1, L1_mem, ?_⟩
    have ht : IsTable P0.dealer L1 ∧ lsender P0.dealer L1 = (0 : Fin 2) := by
      refine ⟨?_, rfl⟩
      show (1 : Fin 2) ≠ (0 : Fin 2)
      decide
    split
    · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · exact absurd ht ‹_›
  have hmem := List.mem_map_of_mem (f := layItem) hmemF
  rw [← hmsg, List.mem_map] at hmem
  obtain ⟨it, hit, heq⟩ := hmem
  have hit' := layItem_key _ _ _ heq
  subst hit'
  unfold r0Priv at hit
  rw [List.mem_flatMap] at hit
  obtain ⟨L, _, hL⟩ := hit
  split at hL
  case isFalse => simp at hL
  case isTrue ht =>
    rw [List.mem_append] at hL
    rcases hL with hL | hL
    · split at hL <;> simp at hL
    · rw [List.mem_singleton] at hL
      simp only [Item.key.injEq] at hL
      obtain ⟨_, hk⟩ := hL
      have h1 := congrArg Prod.fst hk
      simp only [senderKey] at h1
      have a1 : icAlpha P0 vF L1 (1 : Fin 2) = 1 := hα vF (.f 1) rfl
      have a2 : icAlpha P0 vE L (1 : Fin 2) = 0 := by
        unfold icAlpha cf
        have : vE.coinsAt 0 = List.replicate K (.e 1) := rfl
        rw [this]
        have : ∀ n, (List.replicate K (WCoin.e (1:F2) : WCoin F2 F2)).getD n (.f 0) = .e 1 ∨
            (List.replicate K (WCoin.e (1:F2) : WCoin F2 F2)).getD n (.f 0) = .f 0 := by
          intro n
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases this (offIC P0 L + 2 * (dlt P0 + 1) + ((1 : Fin 2) : ℕ)) with h | h <;> rw [h]
      rw [a1, a2] at h1
      exact one_ne_zero ((algebraMap F2 F2).injective h1)
