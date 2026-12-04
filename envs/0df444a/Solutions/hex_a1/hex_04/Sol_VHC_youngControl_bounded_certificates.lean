-- Prove2me | solution 1 for VHC.youngControl_bounded_certificates
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:01:30.516921+00:00
-- url     : https://prove2.me/submissions/ee457af4-c25c-4d4d-add2-641e797ad617

import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
import Theorems.hex_6c.hex_8e.Thm_VHC_youngWinner_iff_certificate
open VHC VHC.YoungControl
private class UniqueCode (α : Type) [Code α] : Prop where
  cancel (a b : α) (u v : List Sym) :
    Code.code a ++ u = Code.code b ++ v → a = b ∧ u = v

private instance : UniqueCode ℕ where
  cancel a := by
    induction a with
    | zero =>
      intro b u v
      cases b with
      | zero => simp [Code.code]
      | succ b => simp [Code.code, List.replicate_succ]
    | succ a ih =>
      intro b u v
      cases b with
      | zero => simp [Code.code, List.replicate_succ]
      | succ b =>
        intro h
        have hc : Code.code a ++ u = Code.code b ++ v := (List.cons.inj h).2
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hc
        exact ⟨rfl, rfl⟩

private instance {α : Type} [Code α] [UniqueCode α] : UniqueCode (List α) where
  cancel a := by
    induction a with
    | nil =>
      intro b u v; cases b <;> simp [Code.code]
    | cons a l ih =>
      intro b u v
      cases b with
      | nil => simp [Code.code]
      | cons b r =>
        intro h
        have hc : Code.code a ++ (Code.code l ++ u) = Code.code b ++ (Code.code r ++ v) := by
          simpa [Code.code, List.append_assoc, List.flatMap_def] using (List.cons.inj h).2
        obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ hc
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hr
        exact ⟨rfl, rfl⟩

private instance {α β : Type} [Code α] [Code β] [UniqueCode α] [UniqueCode β] :
    UniqueCode (α × β) where
  cancel := by
    rintro ⟨a,b⟩ ⟨c,d⟩ u v h
    change (Code.code a ++ Code.code b) ++ u = (Code.code c ++ Code.code d) ++ v at h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := UniqueCode.cancel _ _ _ _ hr
    exact ⟨rfl, rfl⟩

private theorem code_inj {α : Type} [Code α] [UniqueCode α] {u v : α}
    (h : Code.code u = Code.code v) : u = v :=
  (UniqueCode.cancel u v [] [] (by simpa using h)).1

private theorem sublen {α : Type} [Code α] {a b : List α} (h : a.Sublist b) :
    (Code.code a).length ≤ (Code.code b).length := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    simp [Code.code, List.length_append] at ih ⊢
    omega
  | cons_cons x _ ih =>
    simp [Code.code, List.length_append] at ih ⊢
    omega

private theorem appendlen {α : Type} [Code α] (a b : List α) :
    (Code.code (a ++ b)).length ≤ (Code.code a).length + (Code.code b).length := by
  simp [Code.code, List.length_append] <;> omega

private theorem normal_form {α : Type} [Code α] [UniqueCode α]
    (setting : α → Setting) (P : α → Prop)
    (accept : ∀ x, P x ↔ wins (setting x))
    (bounds : ∀ x, 2 ≤ (Code.code x).length ∧
      (Code.code (setting x).fixed).length + (Code.code (setting x).pool).length ≤
        (Code.code x).length) (w : List Sym) :
    w ∈ langOf P ↔ ∃ y : List Sym, y.length ≤ w.length ^ 2 ∧
      ∀ z : List Sym, z.length ≤ w.length ^ 2 → check setting w y z := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨valid,A,subA,budget,hp⟩ := (accept x).mp hx
    obtain ⟨W,subW,weak,dom⟩ := (youngWinner_iff_certificate _ _ _).mp hp
    obtain ⟨hn, hsum⟩ := bounds x
    have hA := sublen subA
    have hW := sublen subW
    have happ := appendlen (setting x).fixed A
    refine ⟨Code.code (A,W), ?_, ?_⟩
    · change (Code.code A ++ Code.code W).length ≤ _
      rw [List.length_append]
      have hlin : (Code.code A).length + (Code.code W).length ≤
          (Code.code x).length * 2 := by omega
      exact hlin.trans (by simpa [pow_two] using Nat.mul_le_mul_left (Code.code x).length hn)
    · intro z _
      exact ⟨x,A,W,rfl,rfl,valid,subA,budget,subW,weak,
        fun Z _ hZ d _ hd => dom d Z hZ hd⟩
  · rintro ⟨y,_,hall⟩
    obtain ⟨x,A,W,rfl,hy,valid,subA,budget,subW,weak,_⟩ := hall [] (Nat.zero_le _)
    refine ⟨x,(accept x).mpr ⟨valid,A,subA,budget,
      (youngWinner_iff_certificate _ _ _).mpr ⟨W,subW,weak,?_⟩⟩,rfl⟩
    intro d Z subZ hd
    obtain ⟨hn,hsum⟩ := bounds x
    have hZ := sublen subZ
    have hA := sublen subA
    have happ := appendlen (setting x).fixed A
    have hzbound : (Code.code Z).length ≤ (Code.code x).length ^ 2 := by
      have hlin : (Code.code Z).length ≤ (Code.code x).length := by omega
      exact hlin.trans (by nlinarith)
    obtain ⟨x',A',W',hx',hy',_,_,_,_,_,test⟩ := hall (Code.code Z) hzbound
    have ex : x = x' := code_inj hx'
    subst x'
    have ep : (A,W) = (A',W') := code_inj (hy.symm.trans hy')
    cases ep
    exact test Z rfl subZ d hd.1 hd

theorem solution :
    (∀ w : List Sym, w ∈ langOf (CCAV true YoungWinner) ↔
      ∃ y : List Sym, y.length ≤ w.length ^ 2 ∧
        ∀ z : List Sym, z.length ≤ w.length ^ 2 → check add w y z) ∧
    (∀ w : List Sym, w ∈ langOf (CCDV YoungWinner) ↔
      ∃ y : List Sym, y.length ≤ w.length ^ 2 ∧
        ∀ z : List Sym, z.length ≤ w.length ^ 2 → check del w y z) := by
  constructor
  · apply normal_form
    · rintro ⟨C,V,U,k,p⟩
      simp [CCAV, wins, add, and_assoc]
    · rintro ⟨C,V,U,k,p⟩
      simp [add, Code.code, List.length_append]
      omega
  · apply normal_form
    · rintro ⟨C,V,k,p⟩
      simp [CCDV, wins, del, and_assoc]
    · rintro ⟨C,V,k,p⟩
      simp [del, Code.code, List.length_append]
      omega
