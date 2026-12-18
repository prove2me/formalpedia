-- Prove2me | solution 1 for FrictionAuction.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:21:28.146336+00:00
-- url     : https://prove2.me/submissions/c264026c-3d77-4b56-b9f4-549a2a8e6d47

import Theorems.hex_27.hex_52.Thm_FrictionAuction_theorem_3_5
import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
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
private lemma minBelow {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (x) (hx : x ∈ demand mk i p) : ∃ y ∈ minDemand mk i p, y ≤ x := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hm z : z ∈ F ↔ z ∈ demand mk i p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1
  obtain ⟨y,hyx,hy⟩ := F.finite_toSet.isPWO.exists_le_minimal ((hm _).2 hx)
  exact ⟨y,⟨(hm _).1 hy.1,fun z hz h => le_antisymm h (hy.2 ((hm _).2 hz) h)⟩,hyx⟩

private lemma minSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ minDemand mk i p, rankMin mk i S p = setSum x S) ∧
      ∀ x ∈ minDemand mk i p, setSum x S ≤ rankMin mk i S p := by
  classical
  let G := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have hm z : z ∈ G ↔ z ∈ minDemand mk i p := by
    simp only [G,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := minBelow mk p i x hx
  have hn : G.Nonempty := ⟨y,(hm _).2 hy⟩
  have he : rankMin mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  exact ⟨⟨z,(hm _).1 hz,hit⟩,fun v hv => G.le_sup' _ ((hm _).2 hv)⟩
private lemma rankSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ maxDemand mk i p, rankMax mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, setSum x S ≤ rankMax mk i S p := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ FrictionAuction.box mk.s := by
    simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have memF (x) : x ∈ F ↔ x ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have extend (x) (hx : x ∈ demand mk i p) : ∃ y ∈ maxDemand mk i p, x ≤ y := by
    obtain ⟨y,hxy,hm⟩ := F.exists_le_maximal ((memF _).2 hx)
    exact ⟨y,⟨(memF _).1 hm.1,fun z hz h => le_antisymm (hm.2 ((memF _).2 hz) h) h⟩,hxy⟩
  let G := (boxFin mk.s).filter (fun x => x ∈ maxDemand mk i p)
  have memG (x) : x ∈ G ↔ x ∈ maxDemand mk i p := by
    simp only [G,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := extend x hx
  have hn : G.Nonempty := ⟨y,(memG _).2 hy⟩
  have he : rankMax mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  refine ⟨⟨z,(memG _).1 hz,hit⟩,fun v hv => ?_⟩
  obtain ⟨w,hw,hle⟩ := extend v hv
  exact (sum_le_sum (fun j (_ : j ∈ S) => hle j)).trans (G.le_sup' _ ((memG _).2 hw))


theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p p' : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hpp' : p ≤ p') (Y : Finset M)
    (hY : ∀ j ∈ Y, p j = p' j) (i : N) :
    (rankMin mk i Y p ≤ rankMin mk i Y p' ∧ rankMax mk i Y p ≤ rankMax mk i Y p') ∧
    (req mk i Y p ≤ req mk i Y p' ∧
      req mk i (Finset.univ \ Y) p' ≤ req mk i (Finset.univ \ Y) p) ∧
    (req mk i (Finset.univ \ Y) p = req mk i (Finset.univ \ Y) p' →
      rankMin mk i Finset.univ p = rankMin mk i Finset.univ p' ∧
        rankMin mk i Y p = rankMin mk i Y p') := by
  obtain ⟨H1,H2,H3,_⟩ := theorem_3_5 mk p p' hp hpp' i
  have sums (x y : M → ℤ) (h : ∀ j, p j = p' j → x j ≤ y j) :
      setSum x Y ≤ setSum y Y := sum_le_sum (fun j hj => h j (hY j hj))
  have h1 : rankMin mk i Y p ≤ rankMin mk i Y p' := by
    obtain ⟨x,hx,hit⟩ := (minSpec mk p i Y).1
    obtain ⟨y,hy,h,_⟩ := H1 x hx
    exact hit ▸ (sums x y h).trans ((minSpec mk p' i Y).2 y hy)
  have h2 : rankMax mk i Y p ≤ rankMax mk i Y p' := by
    obtain ⟨x,hx,hit⟩ := (rankSpec mk p i Y).1
    obtain ⟨y,hy,h,_⟩ := H2 x hx
    exact hit ▸ (sums x y h).trans ((rankSpec mk p' i Y).2 y hy.1)
  have h3 : req mk i Y p ≤ req mk i Y p' := by
    obtain ⟨z,hz,hit⟩ := (req_spec mk p' i Y).1
    obtain ⟨y,hy,hyz⟩ := minBelow mk p' i z hz
    obtain ⟨x,hx,h,_⟩ := H3 y hy
    rw [hit]
    exact ((req_spec mk p i Y).2 x hx.1).trans ((sums x y h).trans (sum_le_sum fun j _ => hyz j))
  obtain ⟨y,hy,hit⟩ := (minSpec mk p' i univ).1
  obtain ⟨x,hx,_,hxy⟩ := H3 y hy
  have htot : rankMin mk i univ p' ≤ rankMin mk i univ p := hit ▸ hxy.trans ((minSpec mk p i univ).2 x hx)
  have invol : univ \ (univ \ Y) = Y := by ext j; simp
  refine ⟨⟨h1,h2⟩,⟨h3,?_⟩,?_⟩ <;>
    rw [requirement_rank_complement mk p hp,requirement_rank_complement mk p' ((show 0 ≤ p from hp).trans hpp')] <;>
    rw [invol] <;> omega
