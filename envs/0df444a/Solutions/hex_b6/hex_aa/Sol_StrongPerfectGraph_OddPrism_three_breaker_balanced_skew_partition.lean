-- Prove2me | solution 1 for StrongPerfectGraph.OddPrism.three_breaker_balanced_skew_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:12.685571+00:00
-- url     : https://prove2.me/submissions/19c78f55-d559-4a8a-b005-861cb7da66c5

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_a3.hex_73.Def_StrongPerfectGraph_OddPrism_IsThreeBreaker
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_0c.hex_69.Def_SPGT_S13ELib
import Theorems.hex_36.hex_e3.Thm_SPGT_S13_lemma_13_2
import Theorems.hex_8a.hex_2e.Thm_StrongPerfectGraph_OddPrism_maximal_staircase_vertex_types
import Theorems.hex_9a.hex_25.Thm_StrongPerfectGraph_OddPrism_connected_set_major_or_banister
import Theorems.hex_b1.hex_c7.Thm_SPGT_S13_lemma_12_5
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
import Theorems.hex_86.hex_34.Thm_SPGT_Tools_lemma_4_3
import Theorems.hex_af.hex_78.Thm_SPGT_Tools_lemma_4_6

open StrongPerfectGraph.OddPrism SPGT.S13E

namespace S13E33

theorem main {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r : List V) (x₁ : V) (h3 : IsThreeBreaker G A C B r x₁) :
    StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨hK, -, -, hx₁B, hx₁nc, hx₁na⟩ := h3
  have hKm := hK.1
  have hKs := hKm.1
  have hS := hKs.1
  have hR := hKs.2.1
  have hrne : r ≠ [] := hR.1.1
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, r.head? = some a₀ := by
    cases r with
    | nil => exact absurd rfl hrne
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, r.getLast? = some b₀ := by
    cases h : r.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hrne
    | some b => exact ⟨b, rfl⟩
  obtain ⟨ha₀L, hb₀R, -⟩ := banister_ends hR ha₀ hb₀
  have hAne : A.Nonempty := hS.1.2.2.2.1
  have hBne : B.Nonempty := hS.1.2.2.2.2.1
  have hdAB : Disjoint A B := hS.1.1
  have hdBC : Disjoint B C := hS.1.2.2.1
  have hab₀ : ¬ G.Adj a₀ b₀ := staircase_ends_nonadj hKs ha₀ hb₀
  have ha₀b₀ : a₀ ≠ b₀ := by
    intro h
    obtain ⟨a, ha⟩ := hAne
    exact hb₀R.2.2 a (Or.inl ha) (h ▸ ha₀L.2.1 a ha)
  -- a maximum right-sequence
  have hrs1 := rs_singleton (A := A) (C := C) hx₁B hx₁nc hx₁na
  obtain ⟨xs, hxs, hmax⟩ := exists_max_rs hrs1
  have hnoext : ∀ v, ¬ SPGT.IsRightSequence G A C B (xs ++ [v]) := by
    intro v hv
    have := hmax _ hv
    simp at this
  have hxslen : 0 < xs.length := by
    have := hmax _ hrs1
    simp at this
    omega
  have hxa₀ := SPGT.S13.lemma_13_2 G hG hK4 hprism h1 h2 A C B r hK a₀ ha₀ xs hxs
  have hxsB : ∀ x ∈ xs, ∀ b ∈ B, G.Adj x b := hxs.2.1
  have hxsS : ∀ x ∈ xs, x ∉ A ∪ B ∪ C := fun x hx hxS => by
    obtain ⟨b, hb, hnb⟩ := exists_nonnbr_B hS hxS
    exact hnb (hxsB x hx b hb)
  set Y : Set V := {v | v ∉ A ∪ B ∪ C ∧ (∀ a ∈ A, G.Adj v a) ∧ ∀ x ∈ xs, G.Adj v x} with hY
  set Z : Set V := {x | x ∈ xs} ∪ Y ∪ B with hZ
  have hmemZ : ∀ v, v ∈ Z ↔ v ∈ xs ∨ v ∈ Y ∨ v ∈ B := by
    intro v
    simp only [hZ, Set.mem_union, Set.mem_ofPred_eq, or_assoc]
  have hAZ : ∀ v ∈ A ∪ C, v ∉ Z := by
    intro v hv hvZ
    have hvS : v ∈ A ∪ B ∪ C := by rcases hv with h | h <;> simp [h]
    rcases (hmemZ v).mp hvZ with h | h | h
    · exact hxsS v h hvS
    · exact h.1 hvS
    · rcases hv with h' | h'
      · exact Set.disjoint_left.mp hdAB h' h
      · exact Set.disjoint_left.mp hdBC h h'
  have hb₀Z : b₀ ∉ Z := by
    intro hZ'
    rcases (hmemZ b₀).mp hZ' with h | h | h
    · exact hab₀ (hxa₀ b₀ h).symm
    · obtain ⟨a, ha⟩ := hAne
      exact hb₀R.2.2 a (Or.inl ha) (h.2.1 a ha)
    · exact hb₀R.1 (by simp [h])
  have ha₀Y : a₀ ∈ Y := ⟨ha₀L.1, ha₀L.2.1, fun x hx => (hxa₀ x hx).symm⟩
  -- central vertices would give a 2-breaker
  have hcentral : ∀ v, IsMajor G A C B r v → IsCentral G A C B r a₀ b₀ v → False := by
    intro v hvM hC
    obtain ⟨x', hx', hvx'⟩ := hvM.2.2.2.2
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    refine h2 ⟨A, C, B, r, {v}, hK, fun q hq => ?_, isConnectedSet_singleton _ v,
      ⟨a, ha, fun q hq => ?_⟩, ⟨b, hb, fun q hq => ?_⟩,
      ⟨a₀, b₀, ha₀, hb₀, ⟨v, Set.mem_singleton v, fun h => hC.2.2.2.1 h.symm⟩,
        ⟨v, Set.mem_singleton v, fun h => hC.2.2.2.2 h.symm⟩⟩, ⟨x', hx', fun q hq => ?_⟩⟩
    · rw [Set.mem_singleton_iff.mp hq]; exact ⟨hC.1, hC.2.1⟩
    · rw [Set.mem_singleton_iff.mp hq]; exact (hC.2.2.1 a (Or.inl ha)).symm
    · rw [Set.mem_singleton_iff.mp hq]; exact (hC.2.2.1 b (Or.inr hb)).symm
    · rw [Set.mem_singleton_iff.mp hq]; exact hvx'.symm
  -- (1) X ∪ Y ∪ B separates A ∪ C from b₀
  have claim1 : ∀ s ∈ A ∪ C, ¬ (SG G Zᶜ).Reachable s b₀ := by
    intro s hs hreach
    set T' : Set V := Zᶜ ∩ (A ∪ B ∪ C)ᶜ with hT'
    set F : Set V := {v | (SG G T').Reachable b₀ v} with hF
    have hb₀T' : b₀ ∈ T' := ⟨hb₀Z, hb₀R.1⟩
    have hb₀F : b₀ ∈ F := SimpleGraph.Reachable.refl _
    have hFT' : ∀ v ∈ F, v ∈ T' := fun v hv => reach_mem hb₀T' hv
    have hatt : ∃ p ∈ A ∪ C, ∃ f ∈ F, G.Adj p f := by
      by_contra hno
      push Not at hno
      have key := reach_closed (G := G) (S := Zᶜ)
        (fun w => w ∈ A ∪ C ∨ (w ∈ T' ∧ w ∉ F)) (Or.inl hs) ?_ hreach
      · rcases key with h | ⟨-, h⟩
        · exact hb₀R.1 (by rcases h with h | h <;> simp [h])
        · exact h hb₀F
      · intro u w hu huw _ hwZ
        by_cases hw : w ∈ A ∪ C
        · exact Or.inl hw
        · right
          have hwT : w ∈ T' := ⟨hwZ, fun h => by
            rcases h with (h | h) | h
            · exact hw (Or.inl h)
            · exact hwZ ((hmemZ w).mpr (Or.inr (Or.inr h)))
            · exact hw (Or.inr h)⟩
          refine ⟨hwT, fun hwF => ?_⟩
          rcases hu with hu | ⟨huT, huF⟩
          · exact hno u hu w hwF huw
          · exact huF (hwF.trans (SimpleGraph.Adj.reachable (SG_adj.mpr ⟨huw.symm, hwT, huT⟩)))
    obtain ⟨p, hp, f, hfF, hpf⟩ := hatt
    have hFS : F ⊆ (B ∪ A ∪ C)ᶜ := fun v hv => by rw [union_swap]; exact (hFT' v hv).2
    rcases connected_set_major_or_banister G hG hK4 hprism h1 B C A r.reverse
        (maximalStaircase_swap hKm) F hFS (connected_of_reach G T' b₀)
        ⟨b₀, hb₀F, leftStar_swap.mpr hb₀R⟩ ⟨p, hp, f, hfF, hpf⟩ with
      ⟨v, hvF, hvM⟩ | ⟨R, hRb, hRF⟩
    · -- a major vertex
      rw [major_swap] at hvM
      have hvM0 := hvM
      have hvZ : v ∉ Z := (hFT' v hvF).1
      obtain ⟨hvS, hvr, ⟨a', ha', hva'⟩, ⟨b', hb', hvb'⟩, -⟩ := hvM
      have hvxs : v ∉ xs := fun h => hvZ ((hmemZ v).mpr (Or.inl h))
      have hvY : v ∉ Y := fun h => hvZ ((hmemZ v).mpr (Or.inr (Or.inl h)))
      have hnotX : (∀ a ∈ A, G.Adj v a) → ∃ y ∈ xs, ¬ G.Adj v y := by
        intro hA
        by_contra hc
        push Not at hc
        exact hvY ⟨hvS, hA, hc⟩
      by_cases hvB : ∀ b ∈ B, G.Adj v b
      · exact hnoext v (rs_snoc hxs hvxs hvB hnotX (fun hA => absurd hva' (hA a' ha')))
      · obtain ⟨-, -, hmajor⟩ := maximal_staircase_vertex_types G hG hK4 hprism h1 A C B r a₀ b₀
          hKm ha₀ hb₀ v hvS hvr
        rcases hmajor hvM0 with hLD | hRD | hC
        · have hvA : ∀ a ∈ A, G.Adj v a := fun a ha => hLD.2.2 a (Or.inl ha)
          obtain ⟨ws, ht⟩ := traj_exists hxs hvxs hvA (hnotX hvA)
          have hanti := traj_antipath hxs.1 ht
          obtain ⟨-, -, -, -, -, -, -, hm⟩ := ht
          obtain ⟨hwsne, hwsxs, hwslast, -⟩ := hm
          have hRDw : ∀ w ∈ ws, IsRightDiagonal G A C B r a₀ w := fun w hw => by
            have hwx := hwsxs w hw
            refine ⟨hxsS w hwx, fun hwr => ?_, fun x hx => ?_⟩
            · have := banister_mem_Bcomplete hR hb₀ hBne hwr (hxsB w hwx)
              subst this
              exact hab₀ (hxa₀ _ hwx).symm
            · rcases hx with hx | hx
              · exact hxsB w hwx x hx
              · rw [Set.mem_singleton_iff.mp hx]; exact hxa₀ w hwx
          have hlen : 0 < ws.length := List.length_pos_iff.mpr hwsne
          have hex : ∃ i, i < ws.length ∧ ∃ w, ws[i]? = some w ∧
              ¬ IsLeftDiagonal G A C B r b₀ w := by
            have hwl : ws.getLast? = some (ws[ws.length - 1]) := by
              rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem (by omega)
            obtain ⟨a, ha, hna⟩ := hwslast _ hwl
            exact ⟨ws.length - 1, by omega, _, List.getElem?_eq_getElem (by omega),
              fun hLD' => hna (hLD'.2.2 a (Or.inl ha))⟩
          obtain ⟨hi0len, wi, hwi, hwiLD⟩ := Nat.find_spec hex
          have hmin : ∀ i < Nat.find hex, ∀ w, ws[i]? = some w →
              IsLeftDiagonal G A C B r b₀ w := by
            intro i hi w hw
            by_contra hc
            exact Nat.find_min hex hi ⟨lt_trans hi hi0len, w, hw, hc⟩
          set i0 := Nat.find hex with hi0
          set qs := v :: ws.take (i0 + 1) with hqs
          have hqsP : IsInducedPath Gᶜ qs := by
            have := isInducedPath_take hanti (n := i0 + 2) (by omega)
            simpa [hqs] using this
          have hqlen : qs.length = i0 + 2 := by
            simp only [hqs, List.length_cons, List.length_take]
            omega
          have hqget : ∀ i, 0 < i → i < i0 + 2 → qs[i]? = ws[i - 1]? := by
            intro i h0 h1
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            simp only [hqs, List.getElem?_cons_succ, List.getElem?_take, Nat.add_sub_cancel]
            rw [if_pos (by omega)]
          have hqlast : qs.getLast? = some wi := by
            rw [List.getLast?_eq_getElem?, hqlen, show i0 + 2 - 1 = i0 + 1 by omega,
              hqget (i0 + 1) (by omega) (by omega)]
            simpa using hwi
          have h125 := SPGT.S13.lemma_12_5 G hG hK4 hprism h1 h2 A C B r a₀ b₀ hK ha₀ hb₀ qs hqsP
            v wi rfl hqlast ?_ ⟨hLD, fun h => hvB (fun b hb => h.2.2 b (Set.mem_union_left _ hb))⟩
            ⟨hRDw wi (List.mem_of_getElem? hwi), hwiLD⟩
          · exact h125.1.2.2 b' (Or.inl hb') hvb'
          · intro i x h0 h1 hx
            rw [hqlen] at h1
            rw [hqget i h0 (by omega)] at hx
            exact ⟨hmin (i - 1) (by omega) x hx, hRDw x (List.mem_of_getElem? hx)⟩
        · exact hvB (fun b hb => hRD.2.2 b (Set.mem_union_left _ hb))
        · exact hcentral v ⟨hvS, hvr, ⟨a', ha', hva'⟩, ⟨b', hb', hvb'⟩, hvM0.2.2.2.2⟩ hC
    · -- a banister
      have hRb' := banister_swap hRb
      obtain ⟨-, -, a, b, ha, hb, haL, hbR, -⟩ := hRb'
      have haF : a ∈ F := hRF a (List.mem_reverse.mp (List.mem_of_mem_head? ha))
      have hbF : b ∈ F := hRF b (List.mem_reverse.mp (List.mem_of_getLast? hb))
      have haZ := (hFT' a haF).1
      have hbZ := (hFT' b hbF).1
      have hbxs : b ∉ xs := fun h => hbZ ((hmemZ b).mpr (Or.inl h))
      have hay : ∃ y ∈ xs, ¬ G.Adj a y := by
        by_contra hc
        push Not at hc
        exact haZ ((hmemZ a).mpr (Or.inr (Or.inl ⟨haL.1, haL.2.1, hc⟩)))
      refine hnoext b (rs_snoc hxs hbxs hbR.2.1 (fun hA => ?_)
        (fun _ => ⟨R.reverse, a, banister_swap hRb, ha, hb, hay⟩))
      obtain ⟨a', ha'⟩ := hAne
      exact absurd (hA a' ha') (hbR.2.2 a' (Or.inl ha'))
  -- the skew partition (Zᶜ, Z)
  have hskew : StrongPerfectGraph.Main.IsSkewPartition G Zᶜ Z := by
    refine ⟨disjoint_compl_left, Set.compl_union_self Z, ?_, ?_⟩
    · intro hc
      obtain ⟨a, ha⟩ := hAne
      exact claim1 a (Or.inl ha) (reach_of_connected hc (hAZ a (Or.inl ha)) hb₀Z)
    · intro hc
      obtain ⟨b, hb⟩ := hBne
      have hx0 : xs[0] ∈ xs := List.getElem_mem hxslen
      have hr := reach_of_connected hc ((hmemZ _).mpr (Or.inl hx0))
        ((hmemZ b).mpr (Or.inr (Or.inr hb)))
      have key := reach_closed (G := Gᶜ) (S := Z) (fun w => w ∈ xs) hx0 ?_ hr
      · exact hxsS b key (by simp [hb])
      · intro u w hu huw _ hwZ
        rcases (hmemZ w).mp hwZ with h | h | h
        · exact h
        · exact absurd (h.2.2 u hu).symm (cadj.mp huw).2
        · exact absurd (hxsB u hu w h) (cadj.mp huw).2
  -- basic facts on Y ∪ B
  have hYB_nAC : ∀ u ∈ Y ∪ B, u ∉ A ∪ C := by
    intro u hu huAC
    rcases hu with hu | hu
    · exact hu.1 (by rcases huAC with h | h <;> simp [h])
    · rcases huAC with h | h
      · exact Set.disjoint_left.mp hdAB h hu
      · exact Set.disjoint_left.mp hdBC hu h
  have hYB_Z : ∀ u ∈ Y ∪ B, u ∈ Z := by
    intro u hu
    rcases hu with hu | hu
    · exact (hmemZ u).mpr (Or.inr (Or.inl hu))
    · exact (hmemZ u).mpr (Or.inr (Or.inr hu))
  have hYB_nbr : ∀ u ∈ Y ∪ B, ∃ s ∈ A ∪ C, G.Adj u s := by
    intro u hu
    rcases hu with hu | hu
    · obtain ⟨a, ha⟩ := hAne
      exact ⟨a, Or.inl ha, hu.2.1 a ha⟩
    · exact B_has_nbr hS hu
  have hleftstar : ∀ u ∈ Y, ¬ G.Adj u b₀ → (∃ b ∈ B, ¬ G.Adj u b) → IsLeftStar G A C B u := by
    intro u hu hub₀ ⟨b, hb, hnb⟩
    by_cases hur : u ∈ r
    · have := banister_mem_Acomplete hR ha₀ hAne hur hu.2.1
      subst this
      exact ha₀L
    · obtain ⟨hcases, hminor, hmajor⟩ := maximal_staircase_vertex_types G hG hK4 hprism h1 A C B
        r a₀ b₀ hKm ha₀ hb₀ u hu.1 hur
      rcases hcases with ⟨hmin, -, -⟩ | ⟨-, hmaj, -⟩ | ⟨-, -, hst⟩
      · rcases (hminor hmin).1 with h | h
        · exact h
        · exact absurd hu.2.1 h
      · rcases hmajor hmaj with hLD | hRD | hC
        · exact absurd (hLD.2.2 b₀ (Or.inr rfl)) hub₀
        · exact absurd (hRD.2.2 b (Set.mem_union_left _ hb)) hnb
        · exact (hcentral u hmaj hC).elim
      · rcases hst with ⟨hL, -⟩ | ⟨hRs, -⟩
        · exact hL
        · obtain ⟨a, ha⟩ := hAne
          exact absurd (hu.2.1 a ha) (hRs.2.2 a (Or.inl ha))
  -- even paths between nonadjacent vertices of Y ∪ B
  have hhalf : ∀ u ∈ Y ∪ B, ∀ v ∈ Y ∪ B, u ≠ v → ¬ G.Adj u v → ¬ G.Adj u b₀ →
      ∃ P, SPGT.IsPathVia G P u v Zᶜ ∧ Even (P.length - 1) := by
    intro u hu v hv huv hnuv hub₀
    have huY : u ∈ Y := by
      rcases hu with h | h
      · exact h
      · exact absurd (hb₀R.2.1 u h).symm hub₀
    rcases hv with hvY | hvB
    · obtain ⟨a, ha⟩ := hAne
      refine ⟨[u, a, v], ⟨ip3 (huY.2.1 a ha) (hvY.2.1 a ha).symm hnuv huv, rfl, rfl, ?_⟩,
        by simp⟩
      rintro z ⟨i, h0, h1, hzi⟩
      simp only [List.length_cons, List.length_nil] at h1
      have hi : i = 1 := by omega
      subst hi
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hzi
      subst hzi
      exact hAZ _ (Or.inl ha)
    · have hL := hleftstar u huY hub₀ ⟨v, hvB, hnuv⟩
      obtain ⟨R1, hR1, hR1v⟩ := rung_to hS hvB
      have hodd := (banister_rung_odd G hG hprism A C B hS r hR).1 R1 hR1
      have hR1len := rung_len hS hR1
      obtain ⟨hR1i, a1, b1, ha1, hb1, ha1A, hb1B, hR1C⟩ := hR1
      rw [hR1v] at hb1
      cases hb1
      have h0 : R1[0]? = some a1 := by rw [← List.head?_eq_getElem?]; exact ha1
      have hlast : R1[R1.length - 1]? = some v := by
        rw [← List.getLast?_eq_getElem?]; exact hR1v
      have hR1S : ∀ i y, R1[i]? = some y → i ≠ 0 → y ∈ B ∪ C := by
        intro i y hy hi
        by_cases hyv : y = v
        · exact Or.inl (hyv ▸ hvB)
        · refine Or.inr (hR1C y (List.mem_of_getElem? hy) (fun h => ?_) hyv)
          subst h
          exact hi (nodup_idx hR1i.2.1 hy h0)
      have hR1AC : ∀ i y, R1[i]? = some y → i + 1 < R1.length → y ∈ A ∪ C := by
        intro i y hy hi
        by_cases hya : y = a1
        · exact Or.inl (hya ▸ ha1A)
        · refine Or.inr (hR1C y (List.mem_of_getElem? hy) hya (fun h => ?_))
          subst h
          have := nodup_idx hR1i.2.1 hy hlast
          omega
      have huR1 : u ∉ R1 := by
        intro h
        obtain ⟨i, -, hi⟩ := mem_getElem? h
        by_cases hi0 : i = 0
        · subst hi0
          rw [h0] at hi
          cases hi
          exact hL.1 (by simp [ha1A])
        · rcases hR1S i u hi hi0 with h' | h'
          · exact hL.1 (by simp [h'])
          · exact hL.1 (by simp [h'])
      refine ⟨u :: R1, ⟨isInducedPath_cons hR1i huR1 ?_, rfl, ?_, ?_⟩, ?_⟩
      · intro i y hy
        constructor
        · intro hadj
          by_contra hi
          exact hL.2.2 y (hR1S i y hy hi) hadj
        · intro hi
          subst hi
          rw [h0] at hy
          cases hy
          exact hL.2.1 a1 ha1A
      · rw [List.getLast?_cons, hR1v]
        rfl
      · rintro z ⟨i, hi0, hi1, hzi⟩
        simp only [List.length_cons] at hi1
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [List.getElem?_cons_succ] at hzi
        exact hAZ z (hR1AC k z hzi (by omega))
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
  have hpath : ∀ u ∈ Y ∪ B, ∀ v ∈ Y ∪ B, u ≠ v → ¬ G.Adj u v →
      ∃ P, SPGT.IsPathVia G P u v Zᶜ ∧ Even (P.length - 1) := by
    intro u hu v hv huv hnuv
    by_cases hub : G.Adj u b₀
    · by_cases hvb : G.Adj v b₀
      · obtain ⟨ℓ, q, hq, h0, hℓ, hint⟩ := exists_path_through (H := G) (S := A ∪ C)
          (fun x hx y hy => reach_of_connected (AC_connected hS) hx hy) (hYB_nAC u hu)
          (hYB_nAC v hv) huv (hYB_nbr u hu) (hYB_nbr v hv)
        have hℓ2 : 2 ≤ ℓ := by
          by_contra hlt
          interval_cases ℓ
          · exact huv (h0.symm.trans hℓ)
          · have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
            rw [h0, hℓ] at this
            exact hnuv this
        have hev := SPGT.RR.apex_even (noOdd_of_berge hG) hq hℓ2 b₀ ?_
          (by rw [h0]; exact hub.symm) (by rw [hℓ]; exact hvb.symm) ?_
        · obtain ⟨hP, hlen⟩ := ip_to_pathVia hq h0 hℓ (S := Zᶜ)
            (fun t h1 h2 => hAZ _ (hint t h1 h2))
          exact ⟨_, hP, by rw [hlen]; exact hev⟩
        · intro t ht heq
          by_cases ht0 : t = 0
          · subst ht0
            rw [h0] at heq
            subst heq
            exact G.loopless.irrefl _ hub
          · by_cases htℓ : t = ℓ
            · subst htℓ
              rw [hℓ] at heq
              subst heq
              exact G.loopless.irrefl _ hvb
            · have := hint t (by omega) (by omega)
              rw [← heq] at this
              exact hb₀R.1 (by rcases this with h | h <;> simp [h])
        · intro t h1 h2
          exact hb₀R.2.2 (q t) (hint t h1 h2)
      · obtain ⟨P, hP, hev⟩ := hhalf v hv u hu (Ne.symm huv) (fun h => hnuv h.symm) hvb
        exact ⟨P.reverse, pathVia_reverse hP, by simpa using hev⟩
    · exact hhalf u hu v hv huv hnuv hub
  by_cases hbad : ∃ u ∈ Z, ∃ v ∈ Z, ∃ P Q, SPGT.IsPathVia G P u v Zᶜ ∧
      SPGT.IsPathVia G Q u v Zᶜ ∧ Odd (P.length - 1) ∧ Even (Q.length - 1)
  · exact (SPGT.Tools.lemma_4_3 G hG Zᶜ Z hskew (Or.inl hbad)).2
  · obtain ⟨b1, hb1⟩ := hBne
    have hb1Z : b1 ∈ Z := hYB_Z b1 (Or.inr hb1)
    set C' : Set V := {v | (SG Gᶜ Z).Reachable b1 v} with hC'
    have hC'comp := isComponentOf_reach Gᶜ hb1Z
    have hC'YB : ∀ c ∈ C', c ∈ Y ∪ B := by
      intro c hc
      refine reach_closed (G := Gᶜ) (S := Z) (fun w => w ∈ Y ∪ B) (Or.inr hb1) ?_ hc
      intro u w hu huw _ hwZ
      rcases (hmemZ w).mp hwZ with h | h | h
      · exfalso
        rcases hu with hu | hu
        · exact (cadj.mp huw).2 (hu.2.2 w h)
        · exact (cadj.mp huw).2 (hxsB w h u hu).symm
      · exact Or.inl h
      · exact Or.inr h
    have hGc : StrongPerfectGraph.Main.IsBerge Gᶜ := by
      unfold StrongPerfectGraph.Main.IsBerge
      rw [compl_compl]
      exact ⟨hG.2, hG.1⟩
    have hskew' : StrongPerfectGraph.Main.IsSkewPartition Gᶜ Z Zᶜ := by
      refine ⟨disjoint_compl_right, Set.union_compl_self Z, hskew.2.2.2, ?_⟩
      rw [compl_compl]
      exact hskew.2.2.1
    refine bsp_of_compl (SPGT.Tools.lemma_4_6 Gᶜ hGc Z Zᶜ hskew' (A ∪ C) (fun v hv => hAZ v hv)
      (by rw [compl_compl]; exact AC_connected hS) ⟨C', hC'comp, ?_⟩ C' hC'comp ?_ ?_)
    · intro c hc hcomp
      obtain ⟨s, hs, hcs⟩ := hYB_nbr c (hC'YB c hc)
      exact (cadj.mp (hcomp s hs)).2 hcs
    · -- even antipaths between adjacent vertices of A ∪ C
      intro u hu v hv hnadj huv _ _
      have hadj : G.Adj u v := by
        by_contra h
        exact hnadj (cadj.mpr ⟨huv, h⟩)
      have hW2conn : ∀ x ∈ B ∪ {a₀}, ∀ y ∈ B ∪ {a₀}, (SG Gᶜ (B ∪ {a₀})).Reachable x y := by
        have hstar : ∀ x ∈ B ∪ {a₀}, (SG Gᶜ (B ∪ {a₀})).Reachable a₀ x := by
          intro x hx
          rcases hx with hx | hx
          · refine SimpleGraph.Adj.reachable (SG_adj.mpr ⟨cadj.mpr ⟨fun h => ha₀L.1 ?_,
              ha₀L.2.2 x (Or.inl hx)⟩, Or.inr rfl, Or.inl hx⟩)
            rw [h]; simp [hx]
          · rw [Set.mem_singleton_iff.mp hx]
        exact fun x hx y hy => (hstar x hx).symm.trans (hstar y hy)
      have hnW : ∀ w ∈ A ∪ C, w ∉ B ∪ {a₀} := by
        intro w hw hwW
        rcases hwW with h | h
        · exact hYB_nAC w (Or.inr h) hw
        · rw [Set.mem_singleton_iff.mp h] at hw
          exact hYB_nAC a₀ (Or.inl ha₀Y) hw
      have hnbrW : ∀ w ∈ A ∪ C, ∃ s ∈ B ∪ {a₀}, Gᶜ.Adj w s := by
        intro w hw
        obtain ⟨b, hb, hnb⟩ := exists_nonnbr_B hS (v := w) (by rcases hw with h | h <;> simp [h])
        exact ⟨b, Or.inl hb, cadj.mpr ⟨fun h => hnW w hw (h ▸ Or.inl hb), hnb⟩⟩
      obtain ⟨ℓ, q, hq, h0, hℓ, hint⟩ := exists_path_through (H := Gᶜ) hW2conn (hnW u hu)
        (hnW v hv) huv (hnbrW u hu) (hnbrW v hv)
      have hℓ2 : 2 ≤ ℓ := by
        by_contra hlt
        interval_cases ℓ
        · exact huv (h0.symm.trans hℓ)
        · have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
          rw [h0, hℓ] at this
          exact hnadj this
      have hqZ : ∀ t, 0 < t → t < ℓ → q t ∈ Z := by
        intro t h1 h2
        rcases hint t h1 h2 with h | h
        · exact hYB_Z _ (Or.inr h)
        · rw [Set.mem_singleton_iff.mp h]; exact hYB_Z _ (Or.inl ha₀Y)
      obtain ⟨hP, hlen⟩ := ip_to_pathVia hq h0 hℓ hqZ
      by_cases hev : Even ℓ
      · exact ⟨_, hP, by rw [hlen]; exact hev⟩
      · exfalso
        by_cases hin : ∃ t, 0 < t ∧ t < ℓ ∧ q t = a₀
        · obtain ⟨t, ht0, htℓ, hqt⟩ := hin
          have hnear : ∀ s, 0 < s → s < ℓ → s ≠ t → (t + 1 = s ∨ s + 1 = t) := by
            intro s hs0 hsℓ hst
            have hqs : q s ∈ B := by
              rcases hint s hs0 hsℓ with h | h
              · exact h
              · exfalso
                have hqs' : q s = q t := (Set.mem_singleton_iff.mp h).trans hqt.symm
                exact hst (hq.inj s t hsℓ.le htℓ.le hqs')
            have : Gᶜ.Adj (q t) (q s) := by
              rw [hqt]
              exact cadj.mpr ⟨fun h => ha₀L.1 (by rw [h]; simp [hqs]), ha₀L.2.2 _ (Or.inl hqs)⟩
            exact (hq.adj t s htℓ.le hsℓ.le).mp this
          have hodd : Odd ℓ := Nat.not_even_iff_odd.mp hev
          have hℓ3 : ℓ = 3 := by
            have e1 : t = 1 ∨ t = 2 := by
              by_cases h : 1 = t
              · omega
              · have := hnear 1 (by omega) (by omega) h
                omega
            have e2 : ℓ ≤ t + 2 := by
              by_cases h : ℓ - 1 = t
              · omega
              · have := hnear (ℓ - 1) (by omega) (by omega) h
                omega
            obtain ⟨k, hk⟩ := hodd
            omega
          subst hℓ3
          have gadj : ∀ i j, i ≤ 3 → j ≤ 3 → i ≠ j → ¬ (i + 1 = j ∨ j + 1 = i) →
              G.Adj (q i) (q j) := by
            intro i j hi hj hij hn
            by_contra h
            exact hn ((hq.adj i j hi hj).mp (cadj.mpr ⟨fun e => hij (hq.inj i j hi hj e), h⟩))
          have gnadj : ∀ i j, i ≤ 3 → j ≤ 3 → (i + 1 = j ∨ j + 1 = i) → ¬ G.Adj (q i) (q j) :=
            fun i j hi hj h => (cadj.mp ((hq.adj i j hi hj).mpr h)).2
          have qne : ∀ i j, i ≤ 3 → j ≤ 3 → i ≠ j → q i ≠ q j :=
            fun i j hi hj hij e => hij (hq.inj i j hi hj e)
          have hq1 : q 1 ∈ Y ∪ B := by
            rcases hint 1 (by omega) (by omega) with h | h
            · exact Or.inr h
            · rw [Set.mem_singleton_iff.mp h]; exact Or.inl ha₀Y
          have hq2 : q 2 ∈ Y ∪ B := by
            rcases hint 2 (by omega) (by omega) with h | h
            · exact Or.inr h
            · rw [Set.mem_singleton_iff.mp h]; exact Or.inl ha₀Y
          obtain ⟨Q, hQ, hQev⟩ := hpath (q 1) hq1 (q 2) hq2 (qne 1 2 (by omega) (by omega) (by omega))
            (gnadj 1 2 (by omega) (by omega) (by omega))
          refine hbad ⟨q 1, hYB_Z _ hq1, q 2, hYB_Z _ hq2, [q 1, q 3, q 0, q 2], Q,
            ⟨ip4 (gadj 1 3 (by omega) (by omega) (by omega) (by omega))
              (gadj 3 0 (by omega) (by omega) (by omega) (by omega))
              (gadj 0 2 (by omega) (by omega) (by omega) (by omega))
              (gnadj 1 0 (by omega) (by omega) (by omega))
              (gnadj 1 2 (by omega) (by omega) (by omega))
              (gnadj 3 2 (by omega) (by omega) (by omega))
              (qne 1 0 (by omega) (by omega) (by omega)) (qne 1 2 (by omega) (by omega) (by omega))
              (qne 3 2 (by omega) (by omega) (by omega)), rfl, rfl, ?_⟩, hQ, ⟨1, by simp⟩, hQev⟩
          rintro z ⟨i, hi0, hi1, hzi⟩
          simp only [List.length_cons, List.length_nil] at hi1
          have hi : i = 1 ∨ i = 2 := by omega
          rcases hi with rfl | rfl
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hzi
            rw [← hzi, hℓ]
            exact hAZ v hv
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hzi
            rw [← hzi, h0]
            exact hAZ u hu
        · apply hev
          refine SPGT.RR.apex_even (noOdd_compl_of_berge hG) hq hℓ2 b₀ ?_ ?_ ?_ ?_
          · intro t ht heq
            by_cases ht0 : t = 0
            · subst ht0
              rw [h0] at heq
              subst heq
              exact hb₀R.1 (by rcases hu with h | h <;> simp [h])
            · by_cases htℓ : t = ℓ
              · subst htℓ
                rw [hℓ] at heq
                subst heq
                exact hb₀R.1 (by rcases hv with h | h <;> simp [h])
              · rcases hint t (by omega) (by omega) with h | h
                · rw [← heq] at h
                  exact hb₀R.1 (by simp [h])
                · rw [← heq] at h
                  exact ha₀b₀ (Set.mem_singleton_iff.mp h).symm
          · rw [h0]
            exact cadj.mpr ⟨fun h => hb₀R.1 (by rw [h]; rcases hu with h' | h' <;> simp [h']),
              hb₀R.2.2 u hu⟩
          · rw [hℓ]
            exact cadj.mpr ⟨fun h => hb₀R.1 (by rw [h]; rcases hv with h' | h' <;> simp [h']),
              hb₀R.2.2 v hv⟩
          · intro t h1 h2 hadj'
            rcases hint t h1 h2 with h | h
            · exact (cadj.mp hadj').2 (hb₀R.2.1 _ h)
            · exact hin ⟨t, h1, h2, Set.mem_singleton_iff.mp h⟩
    · intro u hu v hv huv _ _
      rw [compl_compl]
      obtain ⟨hne, hn⟩ := cadj.mp huv
      exact hpath u (hC'YB u hu) v (hC'YB v hv) hne hn

end S13E33

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (h3 : HasThreeBreaker G) :
    StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G := by
  obtain ⟨A, C, B, r, x, hx⟩ := h3
  exact S13E33.main G hG hK4 hprism h1 h2 A C B r x hx
