-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.observation_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:04:28.831025+00:00
-- url     : https://prove2.me/submissions/e4e30694-595f-4c6f-8093-3adfb23bfddb

import Mathlib
import Definitions.hex_f7.hex_1b.Def_BatchedFacilityLocation_Nonuniform_Batched
open scoped ENNReal NNReal
namespace BFLBridge
open List
section Generic
variable {α : Type*} [DecidableEq α]
def ilv : List α → List α → List (List α)
  | [], Q => [Q]
  | a :: A, [] => [a :: A]
  | a :: A, b :: Q => (ilv A (b :: Q)).map (a :: ·) ++ (ilv (a :: A) Q).map (b :: ·)
termination_by A Q => A.length + Q.length
theorem length_ilv : ∀ (A Q : List α), (ilv A Q).length = (A.length + Q.length).choose A.length
  | [], Q => by simp [ilv]
  | a :: A, [] => by simp [ilv]
  | a :: A, b :: Q => by
    rw [ilv, length_append, length_map, length_map, length_ilv A (b :: Q), length_ilv (a :: A) Q]
    simp only [length_cons]
    rw [show A.length + 1 + (Q.length + 1) = (A.length + Q.length + 1) + 1 by omega,
      Nat.choose_succ_succ]
    congr 2 <;> omega
termination_by A Q => A.length + Q.length
theorem mem_ilv (q : α → Bool) : ∀ (A Q : List α), (∀ a ∈ A, q a = true) → (∀ b ∈ Q, q b = false) →
    ∀ P, P ∈ ilv A Q ↔ P.filter q = A ∧ P.filter (fun x => !q x) = Q
  | [], Q, _, hQ, P => by
    simp only [ilv, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [filter_eq_nil_iff]; intro x hx; simp [hQ x hx]
      · rw [filter_eq_self]; intro x hx; simp [hQ x hx]
    · rintro ⟨h1, h2⟩
      rw [← h2, eq_comm, filter_eq_self]
      intro x hx
      rw [filter_eq_nil_iff] at h1
      simpa using h1 x hx
  | a :: A, [], hA, _, P => by
    simp only [ilv, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [filter_eq_self]; intro x hx; simp [hA x hx]
      · rw [filter_eq_nil_iff]; intro x hx; simp [hA x hx]
    · rintro ⟨h1, h2⟩
      rw [← h1, eq_comm, filter_eq_self]
      intro x hx
      rw [filter_eq_nil_iff] at h2
      simpa using h2 x hx
  | a :: A, b :: Q, hA, hQ, P => by
    have ha : q a = true := hA a mem_cons_self
    have hb : q b = false := hQ b mem_cons_self
    have IH1 := mem_ilv q A (b :: Q) (fun x hx => hA x (mem_cons_of_mem _ hx)) hQ
    have IH2 := mem_ilv q (a :: A) Q hA (fun x hx => hQ x (mem_cons_of_mem _ hx))
    rw [ilv, mem_append, mem_map, mem_map]
    constructor
    · rintro (⟨P', hP', rfl⟩ | ⟨P', hP', rfl⟩)
      · rw [IH1] at hP'
        simp [filter_cons, ha, hP'.1, hP'.2]
      · rw [IH2] at hP'
        simp [filter_cons, hb, hP'.1, hP'.2]
    · rintro ⟨h1, h2⟩
      cases P with
      | nil => simp at h1
      | cons x P' =>
        by_cases hx : q x = true
        · left
          simp only [filter_cons, hx, if_true, Bool.not_true, Bool.false_eq_true, if_false,
            cons.injEq] at h1 h2
          refine ⟨P', ?_, by rw [h1.1]⟩
          rw [IH1]; exact ⟨h1.2, h2⟩
        · right
          have hx' : q x = false := by simpa using hx
          simp only [filter_cons, hx', Bool.false_eq_true, if_false, Bool.not_false, if_true,
            cons.injEq] at h1 h2
          refine ⟨P', ?_, by rw [h2.1]⟩
          rw [IH2]; exact ⟨h1, h2.2⟩
termination_by A Q => A.length + Q.length
theorem nodup_ilv (q : α → Bool) : ∀ (A Q : List α), (∀ a ∈ A, q a = true) →
    (∀ b ∈ Q, q b = false) → (ilv A Q).Nodup
  | [], Q, _, _ => by simp [ilv]
  | a :: A, [], _, _ => by simp [ilv]
  | a :: A, b :: Q, hA, hQ => by
    have ha : q a = true := hA a mem_cons_self
    have hb : q b = false := hQ b mem_cons_self
    have IH1 := nodup_ilv q A (b :: Q) (fun x hx => hA x (mem_cons_of_mem _ hx)) hQ
    have IH2 := nodup_ilv q (a :: A) Q hA (fun x hx => hQ x (mem_cons_of_mem _ hx))
    rw [ilv, nodup_append]
    refine ⟨IH1.map (fun _ _ h => (cons.inj h).2), IH2.map (fun _ _ h => (cons.inj h).2), ?_⟩
    intro x hx y hy hxy
    rw [mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    have := (cons.inj hxy).1
    subst this
    simp [ha] at hb
termination_by A Q => A.length + Q.length
theorem sum_map_flatMap {β γ : Type*} (l : List β) (F : β → List γ) (g : γ → ℝ≥0∞) :
    ((l.flatMap F).map g).sum = (l.map (fun x => ((F x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [flatMap_cons, sum_append, ih]
theorem sum_perms_filter (L : List α) (hL : L.Nodup) (q : α → Bool)
    (H : List α → List α → ℝ≥0∞) :
    ((permutations L).map (fun P => H (P.filter q) (P.filter (fun x => !q x)))).sum =
      ((L.length.choose (L.filter q).length : ℕ) : ℝ≥0∞) *
        ((permutations (L.filter q)).map (fun A =>
          ((permutations (L.filter (fun x => !q x))).map (fun Q => H A Q)).sum)).sum := by
  set L₁ := L.filter q
  set L₂ := L.filter (fun x => !q x)
  have hA : ∀ A ∈ permutations L₁, ∀ a ∈ A, q a = true := by
    intro A hA a ha
    rw [mem_permutations] at hA
    have := hA.subset ha
    simp [L₁, mem_filter] at this
    exact this.2
  have hQ : ∀ Q ∈ permutations L₂, ∀ b ∈ Q, q b = false := by
    intro Q hQ b hb
    rw [mem_permutations] at hQ
    have := hQ.subset hb
    simp [L₂, mem_filter] at this
    exact this.2
  set R := (permutations L₁).flatMap (fun A => (permutations L₂).flatMap (fun Q => ilv A Q))
  have hmemR : ∀ P, P ∈ R ↔ P.filter q ~ L₁ ∧ P.filter (fun x => !q x) ~ L₂ := by
    intro P
    simp only [R, mem_flatMap]
    constructor
    · rintro ⟨A, hA', Q, hQ', hP⟩
      rw [mem_ilv q A Q (hA A hA') (hQ Q hQ')] at hP
      rw [hP.1, hP.2]
      exact ⟨(mem_permutations.1 hA'), (mem_permutations.1 hQ')⟩
    · rintro ⟨h1, h2⟩
      refine ⟨_, mem_permutations.2 h1, _, mem_permutations.2 h2, ?_⟩
      rw [mem_ilv q _ _ (hA _ (mem_permutations.2 h1)) (hQ _ (mem_permutations.2 h2))]
      exact ⟨rfl, rfl⟩
  have hnd1 : L₁.Nodup := hL.filter _
  have hnd2 : L₂.Nodup := hL.filter _
  have hRnd : R.Nodup := by
    rw [nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro A hA'
      rw [nodup_flatMap]
      refine ⟨fun Q hQ' => nodup_ilv q A Q (hA A hA') (hQ Q hQ'), ?_⟩
      refine (nodup_permutations _ hnd2).imp_of_mem ?_
      intro Q Q' hQ1 hQ2 hne P hP hP'
      rw [mem_ilv q A Q (hA A hA') (hQ Q hQ1)] at hP
      rw [mem_ilv q A Q' (hA A hA') (hQ Q' hQ2)] at hP'
      exact hne (hP.2.symm.trans hP'.2)
    · refine (nodup_permutations _ hnd1).imp_of_mem ?_
      intro A A' hA1 hA2 hne P hP hP'
      simp only [mem_flatMap] at hP hP'
      obtain ⟨Q, hQ1, hP⟩ := hP
      obtain ⟨Q', hQ2, hP'⟩ := hP'
      rw [mem_ilv q A Q (hA A hA1) (hQ Q hQ1)] at hP
      rw [mem_ilv q A' Q' (hA A' hA2) (hQ Q' hQ2)] at hP'
      exact hne (hP.1.symm.trans hP'.1)
  have hperm : permutations L ~ R := by
    rw [perm_ext_iff_of_nodup (nodup_permutations _ hL) hRnd]
    intro P
    rw [mem_permutations, hmemR]
    constructor
    · intro h; exact ⟨h.filter _, h.filter _⟩
    · rintro ⟨h1, h2⟩
      exact ((filter_append_perm q P).symm.trans (h1.append h2)).trans (filter_append_perm q L)
  have hlen : L.length = L₁.length + L₂.length := length_eq_length_filter_add q
  rw [(hperm.map _).sum_eq, sum_map_flatMap, ← sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro A hA'
  rw [sum_map_flatMap, ← sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro Q hQ'
  have hc : ∀ P ∈ ilv A Q, H (P.filter q) (P.filter (fun x => !q x)) = H A Q := by
    intro P hP
    rw [mem_ilv q A Q (hA A hA') (hQ Q hQ')] at hP
    rw [hP.1, hP.2]
  rw [map_congr_left hc, map_const', sum_replicate, length_ilv, nsmul_eq_mul,
    (mem_permutations.1 hA').length_eq, (mem_permutations.1 hQ').length_eq, ← hlen]
noncomputable def sAvg {β : Type*} : List (List β) → (List β → ℝ≥0∞) → ℝ≥0∞
  | [], g => g []
  | l :: Ls, g =>
      ((l.permutations.map (fun p => sAvg Ls (fun r => g (p ++ r)))).sum) /
        (l.length.factorial : ℝ≥0∞)
theorem sAvg_map {β γ : Type*} (h : β → γ) :
    ∀ (Ls : List (List β)) (g : List γ → ℝ≥0∞),
      sAvg (Ls.map (map h)) g = sAvg Ls (fun r => g (r.map h))
  | [], g => by simp [sAvg]
  | l :: Ls, g => by
    simp only [List.map_cons, sAvg, length_map]
    congr 1
    rw [← map_permutations, map_map]
    congr 1
    apply map_congr_left
    intro p _
    simp only [Function.comp, sAvg_map h Ls, map_append]
theorem sAvg_singletons {β : Type*} : ∀ (xs : List β) (g : List β → ℝ≥0∞),
    sAvg (xs.map (fun x => [x])) g = g xs
  | [], g => by simp [sAvg]
  | x :: xs, g => by
    have hp : permutations [x] = [[x]] := by simp [List.permutations]
    simp only [List.map_cons, sAvg, hp, map_cons, map_nil, sum_cons, sum_nil, add_zero,
      length_singleton, Nat.factorial_one, Nat.cast_one, div_one]
    rw [sAvg_singletons xs]
    rfl
theorem sum_perms_blocks : ∀ (qs : List (α → Bool)) (L : List α), L.Nodup →
    qs.Pairwise (fun q q' => ∀ x ∈ L, q x = true → q' x = false) →
    ∀ (G : List α → ℝ≥0∞),
    ((permutations L).map (fun P => G (qs.flatMap (fun q => P.filter q)))).sum =
      (L.length.factorial : ℝ≥0∞) * sAvg (qs.map (fun q => L.filter q)) G
  | [], L, _, _, G => by
    simp [sAvg, map_const', sum_replicate, length_permutations, nsmul_eq_mul]
  | q :: qs, L, hL, hd, G => by
    rw [pairwise_cons] at hd
    obtain ⟨hq, hd⟩ := hd
    have hfl : ∀ M : List α, (∀ x ∈ M, x ∈ L) → ∀ q' ∈ qs,
        (M.filter (fun x => !q x)).filter q' = M.filter q' := by
      intro M hM q' hq'
      rw [filter_filter]
      apply filter_congr
      intro x hx
      by_cases h' : q' x = true
      · have := hq q' hq' x (hM x hx)
        cases hqx : q x
        · simp [h']
        · simp [hqx] at this; simp [this] at h'
      · simp at h'; simp [h']
    have step1 : ((permutations L).map (fun P => G ((q :: qs).flatMap (fun q => P.filter q)))) =
        (permutations L).map (fun P => (fun A Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))
          (P.filter q) (P.filter (fun x => !q x))) := by
      apply map_congr_left
      intro P hP
      have hPL : ∀ x ∈ P, x ∈ L := fun x hx => (mem_permutations.1 hP).subset hx
      simp only [flatMap_cons]
      congr 2
      apply flatMap_congr
      intro q' hq'
      exact (hfl P hPL q' hq').symm
    rw [step1, sum_perms_filter L hL q (fun A Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))]
    have hL2 : (L.filter (fun x => !q x)).Nodup := hL.filter _
    have hd2 : qs.Pairwise (fun r r' => ∀ x ∈ (L.filter (fun x => !q x)), r x = true → r' x = false) :=
      hd.imp (fun h x hx => h x (mem_of_mem_filter hx))
    have hIH : ∀ A, ((permutations (L.filter (fun x => !q x))).map (fun Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))).sum
        = ((L.filter (fun x => !q x)).length.factorial : ℝ≥0∞) * sAvg (qs.map (fun q => L.filter q)) (fun r => G (A ++ r)) := by
      intro A
      rw [sum_perms_blocks qs (L.filter (fun x => !q x)) hL2 hd2 (fun r => G (A ++ r))]
      congr 2
      apply map_congr_left
      intro q' hq'
      exact hfl L (fun x hx => hx) q' hq'
    simp only [hIH]
    rw [sum_map_mul_left]
    simp only [List.map_cons, sAvg]
    have hlen : L.length = (L.filter q).length + (L.filter (fun x => !q x)).length := length_eq_length_filter_add q
    have hfac : (L.length.factorial : ℝ≥0∞) =
        ((L.filter q).length.factorial : ℝ≥0∞) * ((L.length.choose (L.filter q).length : ℕ) : ℝ≥0∞) *
          ((L.filter (fun x => !q x)).length.factorial : ℝ≥0∞) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := L.length) (k := (L.filter q).length) (by omega)
      rw [show L.length - (L.filter q).length = (L.filter (fun x => !q x)).length by omega] at this
      rw [← this]; push_cast; ring
    set Y := (map (fun p => sAvg (map (fun q => filter q L) qs) fun r => G (p ++ r))
      (permutations (L.filter q))).sum
    have h0 : ((L.filter q).length.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have ht : ((L.filter q).length.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hY : ((L.filter q).length.factorial : ℝ≥0∞) * (Y / ((L.filter q).length.factorial : ℝ≥0∞)) = Y :=
      ENNReal.mul_div_cancel h0 ht
    rw [hfac, show ∀ a b c d : ℝ≥0∞, a * b * c * d = b * c * (a * d) by intros; ring, hY]
    ring
end Generic
section Obs
open BatchedFacilityLocation.Nonuniform
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem sum_perm_ofFn {n : ℕ} (φ : List (Fin n) → ℝ≥0∞) :
    ∑ τ : Equiv.Perm (Fin n), φ (List.ofFn τ.symm) =
      ((permutations (finRange n)).map φ).sum := by
  rw [← List.sum_toFinset _ (nodup_permutations _ (nodup_finRange n))]
  apply Finset.sum_bij (fun τ _ => List.ofFn τ.symm)
  · intro τ _
    rw [List.mem_toFinset, mem_permutations,
      perm_ext_iff_of_nodup (nodup_ofFn.2 τ.symm.injective) (nodup_finRange n)]
    intro k
    simp only [mem_ofFn, mem_finRange, iff_true]
    exact ⟨τ k, by simp⟩
  · intro τ _ τ' _ h
    have h' := List.ofFn_injective h
    apply Equiv.symm_bijective.injective
    ext k
    exact congrArg Fin.val (congrFun h' k)
  · intro P hP
    rw [List.mem_toFinset, mem_permutations] at hP
    have hlen : P.length = n := by simpa using hP.length_eq
    have hnd : P.Nodup := hP.nodup_iff.2 (nodup_finRange n)
    let g : Fin n → Fin n := fun k => P.get (Fin.cast hlen.symm k)
    have hg : Function.Injective g := by
      intro a b hab
      have := (nodup_iff_injective_get.1 hnd) hab
      exact Fin.cast_injective _ this
    refine ⟨(Equiv.ofBijective g hg.bijective_of_finite).symm, Finset.mem_univ _, ?_⟩
    simp only [Equiv.symm_symm]
    apply List.ext_get (by simp [hlen])
    intro i h1 h2
    simp [g]
  · intro τ _; rfl
noncomputable def avgL (k : ℕ) (g : Fin k → List S) (A : List (List S) → ℝ≥0∞) : ℝ≥0∞ :=
  ((k.factorial : ℝ≥0∞))⁻¹ * ((permutations (finRange k)).map (fun P => A (P.map g))).sum
theorem brExp_eq_avgL (A : List (List S) → ℝ≥0∞) (J : Instance S) :
    brExp A J = avgL J.B (batchList J) A := by
  unfold brExp avgL arrivalSeq
  congr 1
  rw [← sum_perm_ofFn (fun P => A (P.map (batchList J)))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ofFn_eq_map, map_map]
  rfl
theorem avgL_zero (g : Fin 0 → List S) (A : List (List S) → ℝ≥0∞) : avgL 0 g A = A [] := by
  unfold avgL
  simp [finRange_zero, permutations_nil]
theorem avgL_mono (k : ℕ) (g : Fin k → List S) {A A' : List (List S) → ℝ≥0∞}
    (h : ∀ L, A L ≤ A' L) : avgL k g A ≤ avgL k g A' := by
  unfold avgL
  gcongr
  exact sum_le_sum (fun P _ => h _)
theorem restrict_avg (A : List (List S) → ℝ≥0∞) (I : Instance S) (P : List S → Bool) :
    ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin I.B), A ((arrivalSeq I σ).filter P) =
      avgL ((finRange I.B).filter (fun b => P (batchList I b))).length
        (fun j => batchList I (((finRange I.B).filter (fun b => P (batchList I b))).get j)) A := by
  have h1 : ∀ σ : Equiv.Perm (Fin I.B), (arrivalSeq I σ).filter P =
      ((List.ofFn σ.symm).filter (fun b => P (batchList I b))).map (batchList I) := by
    intro σ
    unfold arrivalSeq
    simp only [ofFn_eq_map, filter_map, map_map]
    rfl
  simp_rw [h1]
  rw [sum_perm_ofFn (fun Q => A ((Q.filter (fun b => P (batchList I b))).map (batchList I)))]
  rw [sum_perms_filter (finRange I.B) (nodup_finRange _) (fun b => P (batchList I b))
    (fun X _ => A (X.map (batchList I)))]
  simp only [map_const', sum_replicate, length_permutations, nsmul_eq_mul]
  set Lb := (finRange I.B).filter (fun b => P (batchList I b))
  have hLb : permutations Lb = (permutations (finRange Lb.length)).map (map Lb.get) := by
    rw [map_permutations, map_get_finRange]
  rw [hLb, map_map, length_finRange]
  set X := ((permutations (finRange Lb.length)).map (fun P' => A (P'.map (fun j => batchList I (Lb.get j))))).sum
  have key : ∀ (c : ℝ≥0∞), (map ((fun A_1 => c * A (map (batchList I) A_1)) ∘ map Lb.get)
      (permutations (finRange Lb.length))).sum = c * X := by
    intro c
    rw [← sum_map_mul_left]
    congr 1
    apply map_congr_left
    intro P' _
    simp only [Function.comp_apply, map_map]
    rfl
  rw [key]
  unfold avgL
  set m := (filter (fun x => !P (batchList I x)) (finRange I.B)).length
  have hlen : I.B = Lb.length + m := by
    have := length_eq_length_filter_add (l := finRange I.B) (fun b => P (batchList I b))
    simpa using this
  have hB : (I.B.factorial : ℝ≥0∞) =
      (Lb.length.factorial : ℝ≥0∞) * (((I.B.choose Lb.length : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞)) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := I.B) (k := Lb.length) (by omega)
    rw [show I.B - Lb.length = m by omega] at this
    rw [← this]; push_cast; ring
  have hk0 : (Lb.length.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hc0 : ((I.B.choose Lb.length : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · exact_mod_cast (Nat.factorial_pos _).ne'
  have hct : ((I.B.choose Lb.length : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hcan : ((((I.B.choose Lb.length : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞)))⁻¹ *
      (((I.B.choose Lb.length : ℕ) : ℝ≥0∞) * ((m.factorial : ℝ≥0∞) * X)) = X := by
    rw [← mul_assoc _ (m.factorial : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  rw [hB, ENNReal.mul_inv (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, hcan]
theorem avgL_of_eq_zero {k : ℕ} (hk : k = 0) (g : Fin k → List S) (A : List (List S) → ℝ≥0∞) :
    avgL k g A = A [] := by
  subst hk; exact avgL_zero g A
theorem batchList_ro {k : ℕ} (loc' : Fin k → S) (j : Fin k) :
    batchList (roInstance loc') j = [loc' j] := by
  show ((finRange k).filter (fun i => decide (i = j))).map loc' = _
  rw [List.filter_eq j, List.count_eq_one_of_mem (nodup_finRange k) (mem_finRange j)]
  rfl
theorem brExp_mono {A A' : List (List S) → ℝ≥0∞} (h : ∀ L, A L ≤ A' L) (J : Instance S) :
    brExp A J ≤ brExp A' J := by
  rw [brExp_eq_avgL, brExp_eq_avgL]; exact avgL_mono _ _ h
def subLb (I : Instance S) (pb : Fin I.B → Bool) : List (Fin I.B) := (finRange I.B).filter pb
def subLc (I : Instance S) (pb : Fin I.B → Bool) : List (Fin I.n) :=
  (finRange I.n).filter (fun i => pb (I.batch i))
theorem subLb_nodup (I : Instance S) (pb : Fin I.B → Bool) : (subLb I pb).Nodup :=
  (nodup_finRange _).filter _
theorem subLc_nodup (I : Instance S) (pb : Fin I.B → Bool) : (subLc I pb).Nodup :=
  (nodup_finRange _).filter _
theorem mem_subLb_batch (I : Instance S) (pb : Fin I.B → Bool) (j : Fin (subLc I pb).length) :
    I.batch ((subLc I pb).get j) ∈ subLb I pb := by
  have := List.get_mem (subLc I pb) j
  simp only [subLc, mem_filter, mem_finRange, true_and] at this
  simp only [subLb, mem_filter, mem_finRange, true_and]
  exact this
theorem map_get_filter_aux {α β : Type*} (L : List α) (q : α → Bool) (g : α → β) :
    ((finRange L.length).filter (q ∘ L.get)).map (g ∘ L.get) = (L.filter q).map g := by
  rw [← map_map, ← filter_map, map_get_finRange]
def subInst (I : Instance S) (pb : Fin I.B → Bool) : Instance S where
  n := (subLc I pb).length
  B := (subLb I pb).length
  loc := fun j => I.loc ((subLc I pb).get j)
  batch := fun j => ⟨(subLb I pb).idxOf (I.batch ((subLc I pb).get j)),
    idxOf_lt_length_of_mem (mem_subLb_batch I pb j)⟩
theorem subInst_batch_eq_iff (I : Instance S) (pb : Fin I.B → Bool)
    (j : Fin (subInst I pb).n) (b' : Fin (subInst I pb).B) :
    (subInst I pb).batch j = b' ↔ I.batch ((subLc I pb).get j) = (subLb I pb).get b' := by
  have hm := mem_subLb_batch I pb j
  constructor
  · intro h
    have h' : (subLb I pb).idxOf (I.batch ((subLc I pb).get j)) = b'.val := congrArg Fin.val h
    have := getElem_idxOf (idxOf_lt_length_of_mem hm)
    simp only [h'] at this
    rw [← this]; rfl
  · intro h
    apply Fin.ext
    show (subLb I pb).idxOf (I.batch ((subLc I pb).get j)) = b'.val
    rw [h]
    exact (subLb_nodup I pb).idxOf_getElem _ _
theorem batchList_subInst (I : Instance S) (pb : Fin I.B → Bool) (b' : Fin (subInst I pb).B) :
    batchList (subInst I pb) b' = batchList I ((subLb I pb).get b') := by
  unfold batchList
  have hq : ∀ j, decide ((subInst I pb).batch j = b') =
      decide (I.batch ((subLc I pb).get j) = (subLb I pb).get b') := by
    intro j; exact decide_eq_decide.2 (subInst_batch_eq_iff I pb j b')
  have h1 : (finRange (subInst I pb).n).filter (fun j => decide ((subInst I pb).batch j = b')) =
      (finRange (subLc I pb).length).filter
        ((fun i => decide (I.batch i = (subLb I pb).get b')) ∘ (subLc I pb).get) := by
    apply filter_congr
    intro j _
    exact hq j
  rw [h1]
  refine (map_get_filter_aux (subLc I pb)
    (fun i => decide (I.batch i = (subLb I pb).get b')) I.loc).trans ?_
  congr 1
  unfold subLc
  rw [filter_filter]
  apply filter_congr
  intro i _
  have hb : pb ((subLb I pb).get b') = true := by
    have := List.get_mem (subLb I pb) b'
    simp only [subLb, mem_filter] at this
    exact this.2
  by_cases h : I.batch i = (subLb I pb).get b'
  · simp [h, hb]
  · simp [h]
theorem subInst_valid (I : Instance S) (hI : I.Valid) (pb : Fin I.B → Bool)
    (hne : (subLb I pb).length ≠ 0) : (subInst I pb).Valid := by
  refine ⟨Nat.one_le_iff_ne_zero.2 hne, ?_⟩
  intro b'
  obtain ⟨i, hi⟩ := hI.batch_surjective ((subLb I pb).get b')
  have hb : pb ((subLb I pb).get b') = true := by
    have := List.get_mem (subLb I pb) b'
    simp only [subLb, mem_filter] at this
    exact this.2
  have hiLc : i ∈ subLc I pb := by simp [subLc, mem_filter, hi, hb]
  refine ⟨⟨(subLc I pb).idxOf i, idxOf_lt_length_of_mem hiLc⟩,
    (subInst_batch_eq_iff I pb _ b').2 ?_⟩
  have : (subLc I pb).get ⟨(subLc I pb).idxOf i, idxOf_lt_length_of_mem hiLc⟩ = i :=
    getElem_idxOf (idxOf_lt_length_of_mem hiLc)
  exact (congrArg I.batch this).trans hi
theorem subInst_B_le (I : Instance S) (pb : Fin I.B → Bool) : (subInst I pb).B ≤ I.B := by
  show ((finRange I.B).filter pb).length ≤ I.B
  simpa using length_filter_le pb (finRange I.B)
theorem length_filter_finRange_eq_card {n : ℕ} (q : Fin n → Bool) :
    ((finRange n).filter q).length = (Finset.univ.filter (fun i => q i = true)).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_finRange n).filter q)]
  congr 1
  ext i; simp
theorem subInst_n_le (I : Instance S) (hI : I.Valid) :
    (subInst I (fun b => decide (2 ≤ (batchList I b).length))).n ≤ 2 * (I.n - I.B) := by
  set cnt : Fin I.B → ℕ := fun b => (Finset.univ.filter (fun i => I.batch i = b)).card
  have hcnt : ∀ b, (batchList I b).length = cnt b := by
    intro b
    unfold batchList
    rw [length_map, length_filter_finRange_eq_card]
    simp [cnt]
  have hcnt1 : ∀ b, 1 ≤ cnt b := by
    intro b
    obtain ⟨i, hi⟩ := hI.batch_surjective b
    apply Finset.card_pos.2
    exact ⟨i, by simp [hi]⟩
  have hn : I.n = ∑ b, cnt b := by
    have := Finset.card_eq_sum_card_fiberwise (f := I.batch) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [cnt] using this
  have hJn : (subInst I (fun b => decide (2 ≤ (batchList I b).length))).n =
      ∑ b, (if 2 ≤ cnt b then cnt b else 0) := by
    show (subLc I _).length = _
    unfold subLc
    rw [length_filter_finRange_eq_card]
    rw [Finset.card_eq_sum_card_fiberwise (f := I.batch) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.filter_filter]
    by_cases hb : 2 ≤ cnt b
    · rw [if_pos hb]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩; rw [h, hcnt]; exact hb
    · rw [if_neg hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1
      rw [h2, hcnt] at h1
      exact hb h1
  have hpt : ∀ b, (if 2 ≤ cnt b then cnt b else 0) + 2 ≤ 2 * cnt b := by
    intro b
    have := hcnt1 b
    split_ifs with h <;> omega
  have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpt b)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  rw [hJn]
  omega
theorem openCost_comp_le (f : S → ℝ) (hf : ∀ y, 0 < f y) {k n : ℕ} (a : Fin n → S)
    (g : Fin k → Fin n) : openCost f (fun j => a (g j)) ≤ openCost f a := by
  unfold openCost
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨j, rfl⟩ := hc
    exact ⟨g j, rfl⟩
  · intro c _ _; exact (hf c).le
theorem openCost_nonneg' (f : S → ℝ) (hf : ∀ y, 0 < f y) {n : ℕ} (a : Fin n → S) :
    0 ≤ openCost f a :=
  Finset.sum_nonneg (fun c _ => (hf c).le)
theorem connCost_comp_le {k n : ℕ} (loc a : Fin n → S) (g : Fin k → Fin n)
    (hg : Function.Injective g) (T : Finset (Fin n)) (hT : ∀ j, g j ∈ T) :
    connCost (fun j => loc (g j)) (fun j => a (g j)) ≤ ∑ i ∈ T, dist (loc i) (a i) := by
  unfold connCost
  rw [← Finset.sum_image (f := fun i => dist (loc i) (a i)) (fun x _ y _ h => hg h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    exact hT j
  · intro i _ _; exact dist_nonneg
theorem brExp_subInst (A : List (List S) → ℝ≥0∞) (I : Instance S) (pb : Fin I.B → Bool) :
    brExp A (subInst I pb) = avgL (subLb I pb).length (fun j => batchList I ((subLb I pb).get j)) A := by
  rw [brExp_eq_avgL]
  show avgL (subLb I pb).length (batchList (subInst I pb)) A = _
  congr 1
  funext j
  exact batchList_subInst I pb j
open Classical in
noncomputable def guard0 (A : List (List S) → ℝ≥0∞) (L : List (List S)) : ℝ≥0∞ :=
  if L = [] then 0 else A L
theorem guard0_le (A : List (List S) → ℝ≥0∞) (L : List (List S)) : guard0 A L ≤ A L := by
  unfold guard0; split_ifs <;> simp
theorem guard0_nil (A : List (List S) → ℝ≥0∞) : guard0 A [] = 0 := by
  unfold guard0; simp
theorem combine_eq (A_RO A_BR : List (List S) → ℝ≥0∞) (L : List (List S)) :
    combine A_RO A_BR L = guard0 A_RO (singletonPart L) + guard0 A_BR (nonsingletonPart L) := by
  unfold combine guard0
  congr 1 <;> split_ifs <;> simp_all
theorem singleton_filter (I : Instance S) (b : Fin I.B) (h : (batchList I b).length = 1) :
    ∃ c : Fin I.n, (finRange I.n).filter (fun i => decide (I.batch i = b)) = [c] := by
  apply List.length_eq_one_iff.1
  unfold batchList at h
  rwa [length_map] at h
noncomputable def sClient (I : Instance S) (b : Fin I.B) (h : (batchList I b).length = 1) :
    Fin I.n := Classical.choose (singleton_filter I b h)
theorem sClient_spec (I : Instance S) (b : Fin I.B) (h : (batchList I b).length = 1) :
    (finRange I.n).filter (fun i => decide (I.batch i = b)) = [sClient I b h] :=
  Classical.choose_spec (singleton_filter I b h)
theorem batch_sClient (I : Instance S) (b : Fin I.B) (h : (batchList I b).length = 1) :
    I.batch (sClient I b h) = b := by
  have hm : sClient I b h ∈ (finRange I.n).filter (fun i => decide (I.batch i = b)) := by
    rw [sClient_spec]; exact mem_singleton_self _
  simpa using hm
theorem batchList_sClient (I : Instance S) (b : Fin I.B) (h : (batchList I b).length = 1) :
    batchList I b = [I.loc (sClient I b h)] := by
  unfold batchList
  rw [sClient_spec]; rfl
def pS (I : Instance S) : Fin I.B → Bool := fun b => decide ((batchList I b).length = 1)
def pN (I : Instance S) : Fin I.B → Bool := fun b => decide (2 ≤ (batchList I b).length)
theorem len_of_subLb_pS (I : Instance S) (j : Fin (subLb I (pS I)).length) :
    (batchList I ((subLb I (pS I)).get j)).length = 1 := by
  have := List.get_mem (subLb I (pS I)) j
  simp only [subLb, mem_filter, pS, decide_eq_true_eq] at this
  exact this.2
noncomputable def cl (I : Instance S) (j : Fin (subLb I (pS I)).length) : Fin I.n :=
  sClient I _ (len_of_subLb_pS I j)
theorem cl_injective (I : Instance S) : Function.Injective (cl I) := by
  intro j j' h
  have h1 := batch_sClient I _ (len_of_subLb_pS I j)
  have h2 := batch_sClient I _ (len_of_subLb_pS I j')
  have : (subLb I (pS I)).get j = (subLb I (pS I)).get j' := by
    rw [← h1, ← h2]; exact congrArg I.batch h
  exact (nodup_iff_injective_get.1 (subLb_nodup I (pS I))) this
def T1 (I : Instance S) : Finset (Fin I.n) :=
  Finset.univ.filter (fun i => (batchList I (I.batch i)).length = 1)
def T2 (I : Instance S) : Finset (Fin I.n) :=
  Finset.univ.filter (fun i => 2 ≤ (batchList I (I.batch i)).length)
theorem cl_mem_T1 (I : Instance S) (j : Fin (subLb I (pS I)).length) : cl I j ∈ T1 I := by
  simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold cl
  rw [batch_sClient]
  exact len_of_subLb_pS I j
theorem subLc_mem_T2 (I : Instance S) (j : Fin (subLc I (pN I)).length) :
    (subLc I (pN I)).get j ∈ T2 I := by
  have := List.get_mem (subLc I (pN I)) j
  simp only [subLc, mem_filter, pN, decide_eq_true_eq] at this
  simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
  exact this.2
theorem sing_bound (f : S → ℝ) (hf : ∀ y, 0 < f y) (A_RO : List (List S) → ℝ≥0∞) (CR_RO : ℝ≥0)
    (hRO : ∀ n' : ℕ, 1 ≤ n' → ∀ loc : Fin n' → S,
      brExp A_RO (roInstance loc) ≤ (CR_RO : ℝ≥0∞) * OPT f loc)
    (I : Instance S) (a : Fin I.n → S) :
    ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin I.B),
        guard0 A_RO ((arrivalSeq I σ).filter (fun l => decide (l.length = 1))) ≤
      (CR_RO : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ T1 I, dist (I.loc i) (a i) + openCost f a) := by
  rw [restrict_avg]
  change avgL (subLb I (pS I)).length (fun j => batchList I ((subLb I (pS I)).get j)) _ ≤ _
  set k := (subLb I (pS I)).length with hk
  by_cases hk0 : k = 0
  · rw [avgL_of_eq_zero hk0, guard0_nil]; exact zero_le
  have hg : (fun j => batchList I ((subLb I (pS I)).get j)) =
      batchList (roInstance (fun j : Fin k => I.loc (cl I j))) := by
    funext j
    rw [batchList_ro]
    exact batchList_sClient I _ (len_of_subLb_pS I j)
  rw [hg]
  refine (le_of_eq (brExp_eq_avgL (guard0 A_RO)
    (roInstance (fun j : Fin k => I.loc (cl I j)))).symm).trans ?_
  calc brExp (guard0 A_RO) (roInstance (fun j : Fin k => I.loc (cl I j)))
      ≤ brExp A_RO (roInstance (fun j : Fin k => I.loc (cl I j))) := brExp_mono (guard0_le A_RO) _
    _ ≤ (CR_RO : ℝ≥0∞) * OPT f (fun j : Fin k => I.loc (cl I j)) :=
        hRO k (Nat.one_le_iff_ne_zero.2 hk0) _
    _ ≤ (CR_RO : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ T1 I, dist (I.loc i) (a i) + openCost f a) := by
        gcongr
        refine (iInf_le _ (fun j : Fin k => a (cl I j))).trans ?_
        apply ENNReal.ofReal_le_ofReal
        apply add_le_add
        · exact connCost_comp_le I.loc a (cl I) (cl_injective I) (T1 I) (cl_mem_T1 I)
        · exact openCost_comp_le f hf a (cl I)
theorem ns_bound (f : S → ℝ) (hf : ∀ y, 0 < f y) (A_BR : List (List S) → ℝ≥0∞) (α : ℝ≥0)
    (CR_BR : ℕ → ℕ → ℝ≥0)
    (hBR : ∀ k m : ℕ, ∀ J : Instance S, J.Valid → J.B ≤ k → J.n ≤ m → ∀ a : Fin J.n → S,
      brExp A_BR J ≤
        (α : ℝ≥0∞) * ENNReal.ofReal (connCost J.loc a) +
          (CR_BR k m : ℝ≥0∞) * ENNReal.ofReal (openCost f a))
    (I : Instance S) (hI : I.Valid) (a : Fin I.n → S) :
    ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin I.B),
        guard0 A_BR ((arrivalSeq I σ).filter (fun l => decide (2 ≤ l.length))) ≤
      (α : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ T2 I, dist (I.loc i) (a i)) +
        (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞) * ENNReal.ofReal (openCost f a) := by
  rw [restrict_avg]
  change avgL (subLb I (pN I)).length (fun j => batchList I ((subLb I (pN I)).get j)) _ ≤ _
  by_cases hk0 : (subLb I (pN I)).length = 0
  · rw [avgL_of_eq_zero hk0, guard0_nil]; exact zero_le
  rw [← brExp_subInst]
  have hv := subInst_valid I hI (pN I) hk0
  have hb := subInst_B_le I (pN I)
  have hn := subInst_n_le I hI
  calc brExp (guard0 A_BR) (subInst I (pN I)) ≤ brExp A_BR (subInst I (pN I)) :=
        brExp_mono (guard0_le A_BR) _
    _ ≤ (α : ℝ≥0∞) * ENNReal.ofReal (connCost (subInst I (pN I)).loc
            (fun j => a ((subLc I (pN I)).get j))) +
          (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞) *
            ENNReal.ofReal (openCost f (fun j => a ((subLc I (pN I)).get j))) :=
        hBR I.B (2 * (I.n - I.B)) _ hv hb hn _
    _ ≤ _ := by
        gcongr
        · exact connCost_comp_le I.loc a ((subLc I (pN I)).get)
            (nodup_iff_injective_get.1 (subLc_nodup I (pN I))) (T2 I) (subLc_mem_T2 I)
        · exact openCost_comp_le f hf a _
theorem obs22 (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (A_RO A_BR : List (List S) → ℝ≥0∞) (α CR_RO : ℝ≥0)
    (CR_BR : ℕ → ℕ → ℝ≥0)
    (hBR : ∀ k m : ℕ, ∀ J : Instance S, J.Valid → J.B ≤ k → J.n ≤ m → ∀ a : Fin J.n → S,
      brExp A_BR J ≤
        (α : ℝ≥0∞) * ENNReal.ofReal (connCost J.loc a) +
          (CR_BR k m : ℝ≥0∞) * ENNReal.ofReal (openCost f a))
    (hRO : ∀ n' : ℕ, 1 ≤ n' → ∀ loc : Fin n' → S,
      brExp A_RO (roInstance loc) ≤ (CR_RO : ℝ≥0∞) * OPT f loc)
    (I : Instance S) (hI : I.Valid) (a : Fin I.n → S) :
    brExp (combine A_RO A_BR) I ≤
      ((max α CR_RO : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (connCost I.loc a) +
        ((CR_RO : ℝ≥0∞) + (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞)) *
          ENNReal.ofReal (openCost f a) := by
  have hsplit : brExp (combine A_RO A_BR) I =
      ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin I.B),
          guard0 A_RO ((arrivalSeq I σ).filter (fun l => decide (l.length = 1))) +
        ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin I.B),
          guard0 A_BR ((arrivalSeq I σ).filter (fun l => decide (2 ≤ l.length))) := by
    unfold brExp
    simp only [combine_eq, singletonPart, nonsingletonPart]
    rw [Finset.sum_add_distrib, mul_add]
  rw [hsplit]
  have h1 := sing_bound f hf A_RO CR_RO hRO I a
  have h2 := ns_bound f hf A_BR α CR_BR hBR I hI a
  set c1 := ∑ i ∈ T1 I, dist (I.loc i) (a i)
  set c2 := ∑ i ∈ T2 I, dist (I.loc i) (a i)
  set O := openCost f a
  have hc1 : 0 ≤ c1 := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hc2 : 0 ≤ c2 := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hO : 0 ≤ O := openCost_nonneg' f hf a
  have hdisj : Disjoint (T1 I) (T2 I) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [T1, T2, Finset.mem_filter] at h1 h2
    omega
  have hC : c1 + c2 ≤ connCost I.loc a := by
    rw [← Finset.sum_union hdisj]
    unfold connCost
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => dist_nonneg)
  have hM1 : (CR_RO : ℝ≥0∞) ≤ ((max α CR_RO : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_max_right α CR_RO
  have hM2 : (α : ℝ≥0∞) ≤ ((max α CR_RO : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_max_left α CR_RO
  rw [ENNReal.ofReal_add hc1 hO] at h1
  have hCC : ENNReal.ofReal c1 + ENNReal.ofReal c2 ≤ ENNReal.ofReal (connCost I.loc a) := by
    rw [← ENNReal.ofReal_add hc1 hc2]; exact ENNReal.ofReal_le_ofReal hC
  calc _ ≤ (CR_RO : ℝ≥0∞) * (ENNReal.ofReal c1 + ENNReal.ofReal O) +
        ((α : ℝ≥0∞) * ENNReal.ofReal c2 +
          (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞) * ENNReal.ofReal O) := add_le_add h1 h2
    _ ≤ ((max α CR_RO : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal c1 + ENNReal.ofReal c2) +
        ((CR_RO : ℝ≥0∞) + (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞)) * ENNReal.ofReal O := by
        rw [mul_add, mul_add, add_mul]
        have e1 : (CR_RO : ℝ≥0∞) * ENNReal.ofReal c1 ≤
            ((max α CR_RO : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c1 := by gcongr
        have e2 : (α : ℝ≥0∞) * ENNReal.ofReal c2 ≤
            ((max α CR_RO : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c2 := by gcongr
        calc _ = (CR_RO : ℝ≥0∞) * ENNReal.ofReal c1 + (α : ℝ≥0∞) * ENNReal.ofReal c2 +
              ((CR_RO : ℝ≥0∞) * ENNReal.ofReal O +
                (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞) * ENNReal.ofReal O) := by ring
          _ ≤ _ := by gcongr
    _ ≤ _ := by gcongr
end Obs
end BFLBridge
open MeasureTheory
open BatchedFacilityLocation.Nonuniform in
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (A_RO A_BR : List (List S) → ℝ≥0∞) (α CR_RO : ℝ≥0)
    (CR_BR : ℕ → ℕ → ℝ≥0)
    (hBR : ∀ k m : ℕ, ∀ J : Instance S, J.Valid → J.B ≤ k → J.n ≤ m → ∀ a : Fin J.n → S,
      brExp A_BR J ≤
        (α : ℝ≥0∞) * ENNReal.ofReal (connCost J.loc a) +
          (CR_BR k m : ℝ≥0∞) * ENNReal.ofReal (openCost f a))
    (hRO : ∀ n' : ℕ, 1 ≤ n' → ∀ loc : Fin n' → S,
      brExp A_RO (roInstance loc) ≤ (CR_RO : ℝ≥0∞) * OPT f loc)
    (I : Instance S) (hI : I.Valid) (a : Fin I.n → S) :
    brExp (combine A_RO A_BR) I ≤
      ((max α CR_RO : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (connCost I.loc a) +
        ((CR_RO : ℝ≥0∞) + (CR_BR I.B (2 * (I.n - I.B)) : ℝ≥0∞)) *
          ENNReal.ofReal (openCost f a) :=
  BFLBridge.obs22 f hf A_RO A_BR α CR_RO CR_BR hBR hRO I hI a
