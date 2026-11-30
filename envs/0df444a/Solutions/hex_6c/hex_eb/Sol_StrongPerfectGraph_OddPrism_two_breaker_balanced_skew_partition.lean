-- Prove2me | solution 1 for StrongPerfectGraph.OddPrism.two_breaker_balanced_skew_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:59:58.025004+00:00
-- url     : https://prove2.me/submissions/09e04e0b-5ee5-43df-9bf3-63d68e7c0b85

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Theorems.hex_c8.hex_b5.Thm_SPGT_S13F_claim_12_4_2
import Theorems.hex_e1.hex_b3.Thm_SPGT_S13F_claim_12_4_5
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2

open StrongPerfectGraph.OddPrism

namespace SPGT.S13FM

variable {V : Type*}

theorem walk_list {G : SimpleGraph V} {S : Set V} : ∀ {x y : S} (_ : (G.induce S).Walk x y),
    ∃ P : List V, P.IsChain G.Adj ∧ P.head? = some x.1 ∧ P.getLast? = some y.1 ∧
      ∀ z ∈ P, z ∈ S
  | x, _, .nil => ⟨[x.1], by simp, rfl, rfl, by simp [x.2]⟩
  | x, _, .cons h w => by
    obtain ⟨P, hc, hh, hl, hm⟩ := walk_list w
    refine ⟨x.1 :: P, ?_, rfl, ?_, ?_⟩
    · rcases P with _ | ⟨p, t⟩
      · simp at hh
      · simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact List.IsChain.cons_cons (by simpa [SimpleGraph.induce_adj] using h) hc
    · rcases P with _ | ⟨p, t⟩
      · simp at hh
      · simpa using hl
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact x.2
      · exact hm z hz

theorem conn_list {G : SimpleGraph V} {S : Set V} (hS : StrongPerfectGraph.Main.IsConnectedSet G S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ P : List V, P.IsChain G.Adj ∧ P.head? = some u ∧ P.getLast? = some v ∧ ∀ z ∈ P, z ∈ S := by
  obtain ⟨w⟩ := hS u hu v hv
  exact walk_list w

theorem cross {W : Set V} {R : V → V → Prop} : ∀ (P : List V) (_ : P.IsChain R) (x y : V),
    P.head? = some x → P.getLast? = some y → x ∈ W → y ∉ W →
    ∃ p p', p ∈ W ∧ p' ∉ W ∧ p' ∈ P ∧ R p p'
  | [], _, x, y, hx, _, _, _ => by simp at hx
  | [a], _, x, y, hx, hy, hxW, hyW => by
    simp at hx hy; subst hx; subst hy; exact absurd hxW hyW
  | a :: b :: t, hc, x, y, hx, hy, hxW, hyW => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hc
    by_cases hb : b ∈ W
    · obtain ⟨p, p', h1, h2, h3, h4⟩ := cross (b :: t) hc.2 b y rfl (by simpa using hy) hb hyW
      exact ⟨p, p', h1, h2, List.mem_cons_of_mem _ h3, h4⟩
    · exact ⟨a, b, hxW, hb, by simp, hc.1⟩

end SPGT.S13FM

open SPGT.S13FM

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : HasTwoBreaker G) :
    StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨A, C, B, r, Q0, hQ0⟩ := h2
  -- choose Q of maximum size among 2-breakers with the same staircase
  let cand : Finset (Set V) := Finset.univ.filter (fun Q' => IsTwoBreaker G A C B r Q')
  have hne : cand.Nonempty := ⟨Q0, by simp [cand, hQ0]⟩
  obtain ⟨Q, hQc, hQmax⟩ := Finset.exists_max_image cand (fun Q' => Q'.ncard) hne
  have hQ : IsTwoBreaker G A C B r Q := by simpa [cand] using hQc
  have hmax : ∀ Q' : Set V, IsTwoBreaker G A C B r Q' → Q ⊆ Q' → Q' ⊆ Q := by
    intro Q' hQ' hsub
    have hle := hQmax Q' (by simp [cand, hQ'])
    have := Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    rw [this]
  have c2 := SPGT.S13F.claim_12_4_2 G hG hK4 hprism h1 A C B r Q hQ
  have c5 := SPGT.S13F.claim_12_4_5 G hG hK4 hprism h1 A C B r Q hQ hmax
  obtain ⟨hSM, hQout, hQconn, ⟨aQ, haQA, haQ⟩, ⟨bQ, hbQB, hbQ⟩, ⟨a₀, b₀, ha₀, hb₀, ⟨qa, hqa, hqa'⟩,
    ⟨qb, hqb, hqb'⟩⟩, -⟩ := hQ
  obtain ⟨-, hban, -⟩ := hSM.1.1
  obtain ⟨_, _, a₀', b₀', ha₀', hb₀', hLS, hRS, -⟩ := hban
  rw [ha₀] at ha₀'; cases ha₀'
  rw [hb₀] at hb₀'; cases hb₀'
  set X : Set V := {x | ∀ q ∈ Q, G.Adj x q} with hXdef
  set Bs : Set V := Q ∪ X with hBs
  set As : Set V := Bsᶜ with hAs
  have ha₀mem : a₀ ∈ r := List.mem_of_mem_head? ha₀
  have hb₀mem : b₀ ∈ r := List.mem_of_mem_getLast? hb₀
  have ha₀As : a₀ ∈ As := by
    simp only [hAs, hBs, Set.mem_compl_iff, Set.mem_union, not_or, hXdef, Set.mem_ofPred_eq]
    exact ⟨fun h => (hQout a₀ h).2 ha₀mem, fun h => hqa' (h qa hqa)⟩
  have hb₀As : b₀ ∈ As := by
    simp only [hAs, hBs, Set.mem_compl_iff, Set.mem_union, not_or, hXdef, Set.mem_ofPred_eq]
    exact ⟨fun h => (hQout b₀ h).2 hb₀mem, fun h => hqb' (h qb hqb)⟩
  -- the key consequence of claim (5)
  have key : ∀ P : List V, P.IsChain G.Adj → P.head? = some a₀ → ∀ y, P.getLast? = some y →
      (∀ z ∈ P, z ∈ As) → ∀ s ∈ B ∪ C, ¬ G.Adj y s := by
    intro P hP hh y hy hPA s hs hys
    obtain ⟨z, hz, hzQ⟩ := c5 P hP a₀ y hh hy hLS.2.1 ⟨s, hs, hys⟩
    have := hPA z hz
    simp only [hAs, hBs, Set.mem_compl_iff, Set.mem_union, not_or, hXdef, Set.mem_ofPred_eq] at this
    rcases hzQ with h | h
    · exact this.1 h
    · exact this.2 h
  have hbB : ∃ b, b ∈ B := ⟨bQ, hbQB⟩
  -- a maximal connected subset of As containing a₀
  let cc : Finset (Finset V) := Finset.univ.filter (fun D : Finset V =>
    a₀ ∈ D ∧ (↑D : Set V) ⊆ As ∧ StrongPerfectGraph.Main.IsConnectedSet G (↑D : Set V))
  have hccne : cc.Nonempty := by
    refine ⟨{a₀}, ?_⟩
    simp only [cc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.coe_singleton, Set.singleton_subset_iff]
    refine ⟨ha₀As, ?_⟩
    intro u hu v hv
    simp only [Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; rfl
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cc (fun D => D.card) hccne
  simp only [cc, Finset.mem_filter, Finset.mem_univ, true_and] at hMc
  obtain ⟨ha₀M, hMA, hMconn⟩ := hMc
  have hsp : StrongPerfectGraph.Main.IsSkewPartition G As Bs := by
    refine ⟨disjoint_compl_left, by simp [hAs], ?_, ?_⟩
    · intro hconn
      obtain ⟨P, hP, hh, hl, hPA⟩ := conn_list hconn ha₀As hb₀As
      obtain ⟨b, hb⟩ := hbB
      exact key P hP hh b₀ hl hPA b (Or.inl hb) (hRS.2.1 b hb)
    · intro hconn
      have hqB : qa ∈ Bs := Or.inl hqa
      have haB : aQ ∈ Bs := Or.inr haQ
      obtain ⟨P, hP, hh, hl, hPB⟩ := conn_list hconn hqB haB
      have haQn : aQ ∉ Q := fun h => (hQout aQ h).1 (Or.inl (Or.inl haQA))
      obtain ⟨p, p', hp, hp', hp'P, hpp⟩ := cross P hP qa aQ hh hl hqa haQn
      have hmemP : p' ∈ X := by
        rcases hPB p' hp'P with h | h
        · exact absurd h hp'
        · exact h
      exact ((SimpleGraph.compl_adj G p p').mp hpp).2 ((hmemP p hp).symm)
  have hbX : bQ ∈ Bs := Or.inr hbQ
  have hcomp : StrongPerfectGraph.Main.IsComponentOf G As (↑M : Set V) := by
    refine ⟨⟨a₀, ha₀M⟩, hMA, hMconn, ?_⟩
    intro D hMD hDA hDc
    let D' : Finset V := (Set.toFinite D).toFinset
    have hD' : (↑D' : Set V) = D := by simp [D']
    have hD'c : D' ∈ cc := by
      simp only [cc, Finset.mem_filter, Finset.mem_univ, true_and, hD']
      refine ⟨?_, hDA, hDc⟩
      have : a₀ ∈ (↑D' : Set V) := by rw [hD']; exact hMD ha₀M
      exact this
    have hle := hMmax D' hD'c
    have hsub : M ⊆ D' := by
      intro x hx; have : x ∈ (↑D' : Set V) := by rw [hD']; exact hMD hx
      exact this
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    rw [← hD', ← heq]
  have hlo : SPGT.IsLoose G As Bs := by
    refine Or.inl ⟨bQ, hbX, ↑M, hcomp, ?_⟩
    intro c hc hbc
    obtain ⟨P, hP, hh, hl, hPM⟩ := conn_list hMconn ha₀M hc
    exact key P hP hh c hl (fun z hz => hMA (hPM z hz)) bQ (Or.inl hbQB) hbc.symm
  exact SPGT.Tools.lemma_4_2 G hG As Bs hsp hlo
