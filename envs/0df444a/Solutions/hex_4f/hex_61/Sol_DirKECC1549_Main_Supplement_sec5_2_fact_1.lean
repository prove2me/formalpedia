-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.sec5_2_fact_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:05:57.856376+00:00
-- url     : https://prove2.me/submissions/8e5a9b4d-2f99-4a28-856f-3becf57a3aa7

import Mathlib
import Definitions.hex_66.hex_7d.Def_DirKECC1549_Main_Supplement_VertexConn
import Theorems.hex_62.hex_1c.Thm_DirKECC1549_Main_edge_menger_sufficiency

set_option autoImplicit false
open Finset DirKECC1549.Main.Supplement

open DirKECC1549.Main
private def Available {n m : ℕ} (D : Fin m → Fin n × Fin n) (P : Fin m → Prop) (x y : Fin n) := ∃ p, IsWalk D x p y ∧ ∀ e ∈ p, P e
private lemma av_nil {n m : ℕ} (D : Fin m → Fin n × Fin n) (P : Fin m → Prop) (x : Fin n) : Available D P x x := ⟨[],.nil _,by simp⟩
private lemma av_snoc {n m : ℕ} {D : Fin m → Fin n × Fin n} {P : Fin m → Prop} (e : Fin m) (he : P e) {x : Fin n} (p : Available D P x (D e).1) : Available D P x (D e).2 := by
  obtain ⟨l,w,h⟩ := p
  have append {a b : Fin n} {l : List (Fin m)} (ww : IsWalk D a l b) : b = (D e).1 → IsWalk D a (l++[e]) (D e).2 := by
    induction ww with
    | nil => intro eq; exact .cons _ _ eq.symm (.nil _)
    | cons f l eq w ih => intro last; exact .cons _ _ eq (ih last)
  refine ⟨l++[e],append w rfl,?_⟩; intro z hz; simp only [List.mem_append,List.mem_singleton] at hz; exact hz.elim (h z) (fun eq => eq ▸ he)
private lemma av_ind {n m : ℕ} {D : Fin m → Fin n × Fin n} {P : Fin m → Prop} {x y : Fin n} (p : Available D P x y) (Q : Fin n → Prop) (start : Q x) (step : ∀ e, P e → Q (D e).1 → Q (D e).2) : Q y := by
  obtain ⟨l,w,h⟩ := p; induction w with
  | nil => exact start
  | cons e l eq w ih => exact ih (step e (h e (by simp)) (eq ▸ start)) (fun a ha => h a (List.mem_cons_of_mem _ ha))
private def upperV {n : ℕ} (v : Fin n) : Fin (2*n) := ⟨n+v,by omega⟩
private lemma exit_as {n : ℕ} (C : Finset (Fin n)) (u : Fin n) : exitV C u = if u ∈ C then entryV u else upperV u := by rfl
private lemma split_at {n m k : ℕ} (G : Fin m → Fin n × Fin n) (C : Finset (Fin n)) (v : Fin n) : splitGraph k G C (splitEdge k m v) = if v ∈ C then (upperV v,upperV v) else (entryV v,upperV v) := by
  have h : ¬ k*m+v.val < k*m := by omega
  simp only [splitGraph,splitEdge,h,↓reduceDIte,Nat.add_sub_cancel_left,upperV]
private lemma surviving_copy {n m k : ℕ} (hk : 0 < k) (G : Fin m → Fin n × Fin n) (C : Finset (Fin n)) (F : Finset (Fin (k*m+n))) (small : F.card < k) (e : Fin m) : ∃ a ∉ F, splitGraph k G C a = (exitV C (G e).1,entryV (G e).2) := by
  let b : Fin k ↪ Fin (k*m+n) := ⟨fun i => ⟨e.val*k+i,by have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt e.isLt); rw [Nat.succ_mul,Nat.mul_comm m k] at h; omega⟩,by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; dsimp at h; omega⟩
  have missing : ¬ univ.map b ⊆ F := by intro sub; have := card_le_card sub; simp at this; omega
  obtain ⟨a,ha,absent⟩ := Finset.not_subset.mp missing; obtain ⟨i,_,rfl⟩ := mem_map.mp ha; refine ⟨b i,absent,?_⟩
  have low : (b i).val < k*m := by change e.val*k+i.val < k*m; have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt e.isLt); rw [Nat.succ_mul,Nat.mul_comm m k] at this; omega
  have div : (b i).val/k=e.val := by change (e.val*k+i.val)/k=e.val; rw [Nat.mul_comm e.val k,Nat.mul_add_div hk,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  simp only [splitGraph,low,↓reduceDIte]; rw [show (⟨(b i).val/k,Nat.div_lt_of_lt_mul low⟩ : Fin m) = e by exact Fin.ext div]

theorem solution {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (G : Fin m → Fin n × Fin n)
    (C : Finset (Fin n)) (x y : Fin n) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : KVertexConnected k G x y) :
    KEdgeConnected k (splitGraph k G C) (entryV x) (entryV y) := by
  classical
  let D := splitGraph k G C
  have lift (s t : Fin n) (st : KVertexConnected k G s t) (hs : s ∈ C) (ht : t ∈ C) : HasDisjointPaths D k (entryV s) (entryV t) := by
    apply edge_menger_sufficiency; intro F small
    let X := univ.filter (fun v : Fin n => v ∉ C ∧ splitEdge k m v ∈ F)
    have inj : Function.Injective (splitEdge k m (n:=n)) := by intro u v eq; apply Fin.ext; have := congrArg Fin.val eq; simpa [splitEdge] using this
    have card : X.card ≤ F.card := by
      rw [← Finset.card_image_of_injective X inj]; apply card_le_card; intro a h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hv).2.2
    obtain ⟨path,_⟩ := st X (by simp [X,hs]) (by simp [X,ht]) (card.trans_lt small)
    apply av_ind (D:=G) (P:=fun e => (G e).1 ∉ X ∧ (G e).2 ∉ X) path (fun v => Available D (fun a => a ∉ F) (entryV s) (entryV v)) (av_nil _ _ _)
    intro e safe reached
    have atExit : Available D (fun a => a ∉ F) (entryV s) (exitV C (G e).1) := by
      rw [exit_as]; split_ifs with cin
      · exact reached
      · have clean : splitEdge k m (G e).1 ∉ F := by intro bad; exact safe.1 (mem_filter.mpr ⟨mem_univ _,cin,bad⟩)
        have step := av_snoc (D:=D) (P:=fun a => a ∉ F) (splitEdge k m (G e).1) clean (x:=entryV s)
        simpa [D,split_at,cin] using step (by simpa [D,split_at,cin] using reached)
    obtain ⟨a,clean,edge⟩ := surviving_copy hk G C F small e
    change D a = _ at edge; have step := av_snoc (D:=D) (P:=fun a => a ∉ F) a clean (x:=entryV s); simp only [edge] at step; exact step atExit
  exact Or.inr ⟨lift x y hxy hx hy,lift y x (fun X ny nx h => (hxy X nx ny h).symm) hy hx⟩
