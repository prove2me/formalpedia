-- Prove2me | solution 1 for FullHolant.Supplement.proposition_F_A_1_star_orbit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:00:11.962139+00:00
-- url     : https://prove2.me/submissions/8801c987-4dbd-4776-925f-285685c8bb92

import Mathlib

namespace OrbitAux


def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l1, l2 => l1 ++ l2
  | _ + 1, [], l2 => l2
  | _ + 1, l1, [] => l1
  | n + 1, a :: l1, b :: l2 =>
      if a ≤ b then a :: mergeF n l1 (b :: l2) else b :: mergeF n (a :: l1) l2

theorem mergeF_perm : ∀ (n : ℕ) (l1 l2 : List ℕ), (mergeF n l1 l2).Perm (l1 ++ l2)
  | 0, l1, l2 => by simp [mergeF]
  | _ + 1, [], l2 => by simp [mergeF]
  | _ + 1, a :: l1, [] => by simp [mergeF]
  | n + 1, a :: l1, b :: l2 => by
      unfold mergeF
      split_ifs
      · exact (mergeF_perm n l1 (b :: l2)).cons a
      · refine ((mergeF_perm n (a :: l1) l2).cons b).trans ?_
        simpa using (List.perm_middle (a := b) (l₁ := a :: l1) (l₂ := l2)).symm

def msortF : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n + 1, l =>
      if l.length ≤ 1 then l
      else mergeF l.length (msortF n (l.take (l.length / 2))) (msortF n (l.drop (l.length / 2)))

theorem msortF_perm : ∀ (n : ℕ) (l : List ℕ), (msortF n l).Perm l
  | 0, l => by simp [msortF]
  | n + 1, l => by
      unfold msortF
      split_ifs
      · exact List.Perm.refl l
      · refine (mergeF_perm _ _ _).trans ?_
        refine ((msortF_perm n _).append (msortF_perm n _)).trans ?_
        rw [List.take_append_drop]

def dedupS : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupS (b :: l) else a :: dedupS (b :: l)

theorem mem_dedupS : ∀ (l : List ℕ) (x : ℕ), x ∈ dedupS l ↔ x ∈ l
  | [], x => by simp [dedupS]
  | [a], x => by simp [dedupS]
  | a :: b :: l, x => by
      unfold dedupS
      split_ifs with h
      · rw [mem_dedupS (b :: l) x, h]; simp
      · rw [List.mem_cons, mem_dedupS (b :: l) x]; simp


def S0 : List ℕ := [0, 3, 12, 51, 60, 63]

def actA (σ : List ℕ) (a x : ℕ) : ℕ :=
  ((List.range 6).map (fun i => if x.testBit i then 2 ^ (σ.getD i 0) else 0)).sum ^^^ a

def imgA (σ : List ℕ) (a : ℕ) : ℕ := (S0.map (fun x => 2 ^ actA σ a x)).sum

def permsA : List (List ℕ) := (List.range 6).permutations'

def LA : List ℕ := permsA.flatMap (fun σ => (List.range 64).map (imgA σ))

def ptsA (σ : List ℕ) : List ℕ := S0.map (actA σ 0)

def Fm (p : List ℕ) (a : ℕ) : ℕ := (p.map (fun y => 2 ^ (y ^^^ a))).sum

def srt (p : List ℕ) : List ℕ := p.insertionSort (· ≤ ·)

def QA : List (List ℕ) :=
  [[0, 3, 12, 51, 60, 63],
   [0, 3, 15, 48, 60, 63],
   [0, 3, 20, 43, 60, 63],
   [0, 3, 23, 40, 60, 63],
   [0, 3, 24, 39, 60, 63],
   [0, 3, 27, 36, 60, 63],
   [0, 5, 10, 53, 58, 63],
   [0, 5, 15, 48, 58, 63],
   [0, 5, 18, 45, 58, 63],
   [0, 5, 23, 40, 58, 63],
   [0, 5, 24, 39, 58, 63],
   [0, 5, 29, 34, 58, 63],
   [0, 6, 9, 54, 57, 63],
   [0, 6, 15, 48, 57, 63],
   [0, 6, 17, 46, 57, 63],
   [0, 6, 23, 40, 57, 63],
   [0, 6, 24, 39, 57, 63],
   [0, 6, 30, 33, 57, 63],
   [0, 9, 15, 48, 54, 63],
   [0, 9, 18, 45, 54, 63],
   [0, 9, 20, 43, 54, 63],
   [0, 9, 27, 36, 54, 63],
   [0, 9, 29, 34, 54, 63],
   [0, 10, 15, 48, 53, 63],
   [0, 10, 17, 46, 53, 63],
   [0, 10, 20, 43, 53, 63],
   [0, 10, 27, 36, 53, 63],
   [0, 10, 30, 33, 53, 63],
   [0, 12, 15, 48, 51, 63],
   [0, 12, 17, 46, 51, 63],
   [0, 12, 18, 45, 51, 63],
   [0, 12, 29, 34, 51, 63],
   [0, 12, 30, 33, 51, 63],
   [0, 17, 23, 40, 46, 63],
   [0, 17, 27, 36, 46, 63],
   [0, 17, 29, 34, 46, 63],
   [0, 18, 23, 40, 45, 63],
   [0, 18, 27, 36, 45, 63],
   [0, 18, 30, 33, 45, 63],
   [0, 20, 23, 40, 43, 63],
   [0, 20, 29, 34, 43, 63],
   [0, 20, 30, 33, 43, 63],
   [0, 24, 27, 36, 39, 63],
   [0, 24, 29, 34, 39, 63],
   [0, 24, 30, 33, 39, 63]]

def WA : List ℕ := [0, 300, 120, 420, 60, 480, 6, 258, 126, 378, 18, 486, 2, 244, 122, 364, 4, 482,
  108, 66, 48, 408, 426, 94, 62, 34, 394, 422, 28, 20, 16, 376, 380, 228, 288, 306, 214, 274, 302,
  148, 256, 260, 88, 106, 110]

def L2 : List ℕ := QA.flatMap (fun q => (List.range 64).map (Fm q))

def D2 : List ℕ := dedupS (msortF 13 L2)

def cnt (q : List ℕ) : ℕ := ((List.range 64).filter (fun a => Fm q a = imgA (List.range 6) 0)).length

def CV : List ℕ := QA.map cnt

def lk (q : List ℕ) : ℕ := ((QA.zip CV).find? (fun p => p.1 = q)).elim 0 Prod.snd

theorem img_eq (σ : List ℕ) (a : ℕ) : imgA σ a = Fm (srt (ptsA σ)) a := by
  have hp : (srt (ptsA σ)).Perm (ptsA σ) := List.perm_insertionSort _ _
  unfold Fm
  rw [(hp.map _).sum_eq]
  unfold imgA ptsA
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, actA, Nat.xor_zero]

theorem K1 : ∀ σ ∈ permsA, srt (ptsA σ) ∈ QA := by decide +kernel

theorem K2 : (∀ i ∈ WA, i < 720) ∧ QA = WA.map (fun i => srt (ptsA (permsA.getD i []))) := by
  decide +kernel

theorem K0 : permsA.length = 720 := by decide +kernel

theorem K3 : D2.IsChain (· < ·) ∧ D2.length = 480 := by decide +kernel

theorem K5 : ∀ q ∈ QA, cnt q = lk q := by decide +kernel

theorem K6 : (permsA.map (fun σ => lk (srt (ptsA σ)))).sum = 96 := by decide +kernel

theorem memLA (x : ℕ) : x ∈ LA ↔ x ∈ L2 := by
  unfold LA L2
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨σ, hσ, a, ha, rfl⟩
    exact ⟨_, K1 σ hσ, a, ha, (img_eq σ a).symm⟩
  · rintro ⟨q, hq, a, ha, rfl⟩
    rw [K2.2] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have hi' : i < permsA.length := by rw [K0]; exact K2.1 i hi
    refine ⟨permsA.getD i [], ?_, a, ha, (img_eq _ a)⟩
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'

theorem main : LA.length = 46080 ∧ LA.toFinset.card = 480 ∧
    (permsA.flatMap (fun σ => (List.range 64).filter
      (fun a => imgA σ a = imgA (List.range 6) 0))).length = 96 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold LA
    simp only [List.length_flatMap, List.length_map, List.length_range]
    rw [List.map_const', List.sum_replicate, K0]
    rfl
  · have e : LA.toFinset = D2.toFinset := by
      ext x
      simp only [List.mem_toFinset, memLA]
      unfold D2
      rw [mem_dedupS]
      exact (msortF_perm 13 L2).mem_iff.symm
    have hnd : D2.Nodup := by
      have hp := (List.isChain_iff_pairwise.1 K3.1)
      exact hp.imp (fun h => ne_of_lt h)
    rw [e, List.toFinset_card_of_nodup hnd, K3.2]
  · rw [List.length_flatMap]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun σ hσ => ?_)) K6
    rw [← K5 _ (K1 σ hσ)]
    unfold cnt
    simp only [img_eq]

end OrbitAux

open OrbitAux in
theorem solution :
    let Sstar : List ℕ := [0, 3, 12, 51, 60, 63]
    let act : List ℕ → ℕ → ℕ → ℕ := fun σ a x =>
      ((List.range 6).map (fun i => if x.testBit i then 2 ^ (σ.getD i 0) else 0)).sum ^^^ a
    let img : List ℕ → ℕ → ℕ := fun σ a => (Sstar.map (fun x => 2 ^ act σ a x)).sum
    let L := (List.range 6).permutations'.flatMap (fun σ => (List.range 64).map (img σ))
    L.length = 46080 ∧ L.toFinset.card = 480 ∧
      ((List.range 6).permutations'.flatMap
        (fun σ => (List.range 64).filter (fun a => img σ a = img (List.range 6) 0))).length = 96 :=
  main
