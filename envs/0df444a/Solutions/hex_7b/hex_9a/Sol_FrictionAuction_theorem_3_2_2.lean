-- Prove2me | solution 2 for FrictionAuction.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:50.309274+00:00
-- url     : https://prove2.me/submissions/638f22dd-0ed1-4aee-ab7e-9e49c89d124c

import Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_bc.hex_55.Thm_FrictionAuction_lemma_2_5
import Theorems.hex_01.hex_ae.Thm_FrictionAuction_proposition_3_11
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩

private lemma noContact {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p q : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ q) (hq : IsEquilibriumPrice mk q)
    (X : Finset M) (hX : IsMinMaxOverDemanded mk p X) (j : M) (hj : j ∈ X) : p j < q j := by
  classical
  by_contra! hn
  let B := X.filter (fun k => p k < q k)
  let A := X \ B
  have hjB : j ∉ B := by simp [B,not_lt.mpr hn]
  have hBX : B ⊆ X := filter_subset ..
  have strict : overDemand mk B p < overDemand mk X p := by
    apply lt_of_le_of_ne (hX.1 B)
    intro h
    exact hjB (hX.2 B (fun Z => h ▸ hX.1 Z) hj)
  let d : M → ℝ := fun k => if k ∈ B then 1 else 0
  have hd k : 0 ≤ d k := by dsimp [d]; split <;> norm_num
  have hs : posSupp d = B := by ext k; by_cases h : k ∈ B <;> simp [posSupp,d,h]
  obtain ⟨δ,hδ,H⟩ := active_requirement_after_perturbation mk p d hp hd
  let b := (insert δ (B.image (fun k => q k - p k))).min' (insert_nonempty ..)
  have hb k (hk : k ∈ B) : b ≤ q k - p k := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hk))
  have hbδ : b ≤ δ := min'_le _ _ (mem_insert_self ..)
  have hpos : 0 < b := by
    have hmem := min'_mem (insert δ (B.image (fun k => q k - p k))) (insert_nonempty ..)
    change b ∈ insert δ _ at hmem
    rcases mem_insert.mp hmem with h | h
    · exact h ▸ hδ
    · obtain ⟨k,hk,h⟩ := mem_image.mp h
      exact h ▸ sub_pos.mpr (mem_filter.mp hk).2
  obtain ⟨e,he,heb⟩ := exists_between hpos
  let r := p + e • d
  have hpr : p ≤ r := fun k => le_add_of_nonneg_right (mul_nonneg he.le (hd k))
  have hrq : r ≤ q := by
    intro k
    by_cases hk : k ∈ B
    · change p k + e * d k ≤ q k
      simp only [d,if_pos hk,mul_one]
      linarith [hb k hk]
    · simpa [r,d,hk] using hle k
  have hsame k (hk : k ∈ A) : r k = q k := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hk
    have eq := le_antisymm (hle k) (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hx,h⟩)))
    simpa [r,d,hn] using eq
  have tight := H e he (heb.trans_le hbδ)
  rw [hs] at tight
  have sumid (x : M → ℤ) : setSum x A + setSum x B = setSum x X := sum_sdiff hBX
  have each (i : N) : req mk i X p ≤ req mk i A q + req mk i B p := by
    obtain ⟨x,hx,hit⟩ := (req_spec mk r i A).1
    obtain ⟨hx0,eq⟩ := tight i x hx
    have mon := (proposition_3_6 mk r q (hp.trans hpr) hrq A hsame i).2.1.1
    linarith [(req_spec mk p i X).2 x hx0,sumid x]
  have hsums := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib] at hsums
  have ho := ((lemma_2_5 mk q hq.1).mp hq).1 A
  unfold overDemand at ho strict
  linarith [sumid mk.s]

private lemma stepBound {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d p' q : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ q) (hq : IsEquilibriumPrice mk q)
    (it : IsIteration mk p d p') : 0 ≤ p' ∧ p' ≤ q := by
  classical
  obtain ⟨hLS,hn,c,hc,rfl⟩ := it
  have hc0 : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
  have hnn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ p + r • d := fun k => add_nonneg (hp k) (mul_nonneg hr (hLS.1 k))
  refine ⟨hnn _ hc0,?_⟩
  let f := fun k => (q k - p k) / d k
  obtain ⟨j,hj,hmin⟩ := (posSupp d).exists_min_image f hn
  have pos k : k ∈ posSupp d ↔ 0 < d k := by simp [posSupp]
  have h0 : 0 ≤ f j := div_nonneg (sub_nonneg.mpr (hle j)) ((pos _).mp hj).le
  have hbd : p + f j • d ≤ q := by
    intro k
    change p k + f j * d k ≤ q k
    by_cases hk : k ∈ posSupp d
    · have h := (le_div_iff₀ ((pos _).mp hk)).mp (hmin k hk)
      linarith
    · have eq : d k = 0 := le_antisymm (not_lt.mp (fun h => hk ((pos _).mpr h))) (hLS.1 k)
      simpa [eq] using hle k
  have hcj : c ≤ f j := by
    apply hc.2
    intro lam hlam
    by_contra! h
    have hX := hlam.2 (f j) h0 h
    have hj' := noContact mk _ q (hnn _ h0) hbd hq _ hX j hj
    change p j + (q j - p j) / d j * d j < q j at hj'
    rw [div_mul_cancel₀ _ ((pos _).mp hj).ne'] at hj'
    linarith
  exact fun k => (add_le_add_right (mul_le_mul_of_nonneg_right hcj (hLS.1 k)) (p k)).trans (hbd k)

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsRun mk T P D) :
    IsEquilibriumPrice mk (P T) ∧ ∀ p' : M → ℝ, IsEquilibriumPrice mk p' → P T ≤ p' := by
  classical
  have hpos (t : ℕ) (ht : t ≤ T) : 0 ≤ P t := by
    induction t with
    | zero => simp [hrun.1.1]
    | succ t ih =>
      obtain ⟨hs,_,c,hc,hp⟩ := hrun.1.2 t (by omega)
      have h0 : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
      rw [hp]
      exact fun j => add_nonneg (ih (by omega) j) (mul_nonneg h0 (hs.1 j))
  constructor
  · apply (lemma_2_5 mk _ (hpos T le_rfl)).2
    refine ⟨fun Y => (hrun.2.1 Y).trans ?_,(proposition_3_11 mk T P D hrun.1).1 T le_rfl⟩
    have he i : req mk i ∅ (P T) = 0 := by
      obtain ⟨x,_,h⟩ := (req_spec mk (P T) i ∅).1
      simpa [setSum] using h
    simp [overDemand,setSum,he]
  · intro q hq
    have bound (t : ℕ) (ht : t ≤ T) : P t ≤ q := by
      induction t with
      | zero => rw [hrun.1.1]; exact hq.1
      | succ t ih =>
        exact (stepBound mk _ _ _ q (hpos t (by omega)) (ih (by omega)) hq
          (hrun.1.2 t (by omega))).2
    exact bound T le_rfl
