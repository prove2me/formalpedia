-- Prove2me | solution 1 for SPGT.S58.choice_is_appearance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:33:52.483206+00:00
-- url     : https://prove2.me/submissions/90c27561-db56-461c-8cfc-f9d698918fb5

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_79.hex_c0.Thm_SPGT_S58_lemma_8_1
import Theorems.hex_73.hex_3e.Thm_SPGT_S58_parity_potential

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem S58g_chain_zip {α : Type*} (R : α → α → Prop) : ∀ l : List α, l.IsChain R → ∀ x ∈ l.zip l.tail, R x.1 x.2
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | a :: b :: t, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact S58g_chain_zip R (b :: t) h.2 x hx

theorem S58g_cyc_adj {α : Type*} (R : α → α → Prop) (c : List α) (hc : c ≠ [])
    (h : (c ++ c.take 1).IsChain R) : ∀ x ∈ c.zip (c.tail ++ c.take 1), R x.1 x.2 := by
  intro x hx
  apply S58g_chain_zip R _ h
  have hl : c.length = (c.tail ++ c.take 1).length := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc; simp
  have : (c ++ c.take 1).tail = (c.tail ++ c.take 1) ++ [] := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc; simp
  rw [this, List.zip_append hl]
  exact List.mem_append_left _ hx

theorem S58g_choice_app {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R) : IsAppearance J G R := by
  obtain ⟨s1, s2, s3, s4, s5, s6, Rs, hRs, hpar⟩ := hS
  have hSfull : IsStripSystem J G S N := ⟨s1, s2, s3, s4, s5, s6, Rs, hRs, hpar⟩
  have hsub : ∀ u v, J.Adj u v → ∀ y ∈ R u v, y ∈ S u v := fun u v huv y hy =>
    (hR u v huv).1.2.1 y hy
  refine ⟨fun u v huv => ⟨(hR u v huv).1.1, (hR u v huv).2⟩, ?_, ?_, ?_, ?_⟩
  · intro u v w x huv hwx hne y hy hy'
    exact Set.disjoint_left.mp (s2 u v w x huv hwx hne) (hsub u v huv y hy) (hsub w x hwx y hy')
  · intro u v w x huv hwx a b c d y hy z hz
    exact s5 u v w x huv hwx a b c d y (hsub u v huv y hy) z (hsub w x hwx z hz)
  · intro u v w huv huw hvw y hy z hz
    rw [s6 u v w huv huw hvw y (hsub u v huv y hy) z (hsub u w huw z hz),
      (hR u v huv).1.2.2.1 y hy, (hR u w huw).1.2.2.1 z hz]
  · have hconn : J.Connected := by
      have h := hJ.2 ∅ (by simp)
      have e : ((↑(∅ : Finset W) : Set W)ᶜ) = Set.univ := by simp
      rw [e] at h
      exact (SimpleGraph.induceUnivIso J).connected_iff.mp h
    obtain ⟨col, hcol⟩ := SPGT.S58.parity_potential J hconn (fun u v => ((R u v).length : ZMod 2))
      (fun u v huv => by simp only [(hR u v huv).2, List.length_reverse]) (by
        intro c hc
        obtain ⟨h3c, hnd, hch⟩ := hc
        have hne : c ≠ [] := by
          intro h; rw [h] at h3c; simp at h3c
        have hadj := S58g_cyc_adj J.Adj c hne hch
        have hpt : ∀ x ∈ c.zip (c.tail ++ c.take 1),
            ((R x.1 x.2).length : ZMod 2) =
              (((fun x : W × W => (Rs x.1 x.2).length - 1) x : ℕ) : ZMod 2) + 1 := by
          intro x hx
          have hxa := hadj x hx
          have h81 := SPGT.S58.lemma_8_1 G hG J hJ S N hSfull x.1 x.2 hxa _ _
            (hR x.1 x.2 hxa).1 (hRs x.1 x.2 hxa).1
          have hpos : 1 ≤ (Rs x.1 x.2).length :=
            List.length_pos_iff.mpr (hRs x.1 x.2 hxa).1.1.1
          rw [(ZMod.natCast_eq_natCast_iff' _ _ 2).mpr h81, Nat.cast_sub hpos]
          push_cast; ring
        rw [List.map_congr_left hpt, List.sum_map_add, List.map_const', List.sum_replicate]
        have hlen : (c.zip (c.tail ++ c.take 1)).length = c.length := by
          obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne; simp
        rw [hlen]
        have hp := hpar c ⟨h3c, hnd, hch⟩
        have hp' : (((List.map (fun x : W × W => (Rs x.1 x.2).length - 1)
            (c.zip (c.tail ++ c.take 1))).sum : ℕ) : ZMod 2) = (c.length : ZMod 2) :=
          (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hp
        have hc' : (List.map (fun a => (((fun x : W × W => (Rs x.1 x.2).length - 1) a : ℕ) : ZMod 2))
            (c.zip (c.tail ++ c.take 1))).sum = (((List.map (fun x : W × W => (Rs x.1 x.2).length - 1)
            (c.zip (c.tail ++ c.take 1))).sum : ℕ) : ZMod 2) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [hc', hp', nsmul_eq_mul, mul_one]
        exact CharTwo.add_self_eq_zero _)
    exact ⟨col, hcol⟩

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R) : IsAppearance J G R :=
  S58g_choice_app G hG J hJ S N hS R hR
