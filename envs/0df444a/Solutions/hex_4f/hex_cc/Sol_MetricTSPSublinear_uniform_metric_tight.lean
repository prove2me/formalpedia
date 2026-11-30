-- Prove2me | solution 1 for MetricTSPSublinear.uniform_metric_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:23.978136+00:00
-- url     : https://prove2.me/submissions/24525138-92f2-4c86-a45b-214b625b2ffa

import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card
import Theorems.hex_30.hex_fc.Thm_MetricTSPSublinear_cutLP_star
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

open MetricTSPSublinear CombOpt.SpanningTree in
theorem solution {n : ℕ} (hn : 2 ≤ n) :
    DoublingMST.IsMetric (fun i j : Fin n => if i = j then (0 : ℝ) else 1) ∧
    DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 ∧
    cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ = (n : ℝ) / 2 ∧
    (n : ℝ) * DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      2 * ((n : ℝ) - 1) * cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ := by
  classical
  set u : Fin n → Fin n → ℝ := fun i j => if i = j then (0 : ℝ) else 1 with hu
  have hmet : DoublingMST.IsMetric u := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · simp only [hu]; split_ifs with h <;> simp [h]
    · simp only [hu]; split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)
    · show (if x = z then (0 : ℝ) else 1) ≤ (if x = y then 0 else 1) + (if y = z then 0 else 1)
      by_cases hxy : x = y
      · subst hxy; by_cases hxz : x = z <;> simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxy]
        · rw [if_neg hxy, if_neg hyz]; split_ifs <;> norm_num
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hK : cutLP u Finset.univ = (n : ℝ) / 2 := by
    have h := cutLP_star u hmet Finset.univ (by simpa using hn) (fun _ => (1 : ℝ) / 2)
      (fun _ _ => by norm_num) (fun a _ b _ hab => by simp only [hu, if_neg hab]; norm_num)
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- every spanning tree has `n - 1` non-loop edges, each of weight `1`
  have hnodiag : ∀ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsForest T →
      ∀ e ∈ T, ¬ e.IsDiag := by
    intro T hT e he hdiag
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hdiag
      subst hdiag
      apply hT
      refine ⟨a, Graph.Walk.cons s(a, a) rfl (Graph.Walk.nil a), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp [Graph.Walk.edges]
        · simp [Graph.Walk.support]
        · simp [Graph.Walk.edges]
      · intro e' he'
        simp [Graph.Walk.edges] at he'
        rw [he']; exact he
  have htw : ∀ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T →
      DoublingMST.treeWeight u T = (n : ℝ) - 1 := by
    intro T hT
    have hcard := (isSpanningTree_iff_card (DoublingMST.completeGraph n) T hT.1).mp hT
    rw [Fintype.card_fin] at hcard
    have hcardR : (T.card : ℝ) = (n : ℝ) - 1 := by
      have : ((T.card : ℤ) : ℝ) = ((n : ℤ) - 1 : ℤ) := by rw [hcard]
      push_cast at this; exact this
    unfold DoublingMST.treeWeight
    rw [← hcardR, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hnd := hnodiag T hT.2 e he
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hnd
      show min (u a b) (u b a) = _
      simp only [hu, if_neg hnd, if_neg (Ne.symm hnd), min_self, Nat.cast_one]
  -- a star spanning tree exists
  set z : Fin n := ⟨0, by omega⟩ with hz
  set T0 : Finset (Sym2 (Fin n)) := (Finset.univ.erase z).image (fun i => s(z, i)) with hT0
  have hmemT0 : ∀ i, i ≠ z → s(z, i) ∈ T0 := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
  have hconn : (DoublingMST.completeGraph n).SpanConnected T0 := by
    intro a b
    by_cases ha : a = z <;> by_cases hb : b = z
    · subst ha; subst hb
      exact ⟨Graph.Walk.nil _, by simp [Graph.Walk.edges]⟩
    · subst ha
      refine ⟨Graph.Walk.cons s(z, b) rfl (Graph.Walk.nil b), ?_⟩
      intro e he; simp [Graph.Walk.edges] at he; rw [he]; exact hmemT0 b hb
    · subst hb
      refine ⟨Graph.Walk.cons s(a, z) rfl (Graph.Walk.nil z), ?_⟩
      intro e he; simp [Graph.Walk.edges] at he; rw [he, Sym2.eq_swap]; exact hmemT0 a ha
    · refine ⟨Graph.Walk.cons s(a, z) rfl (Graph.Walk.cons s(z, b) rfl (Graph.Walk.nil b)), ?_⟩
      intro e he; simp [Graph.Walk.edges] at he
      rcases he with rfl | rfl
      · rw [Sym2.eq_swap]; exact hmemT0 a ha
      · exact hmemT0 b hb
  have hT0card : (T0.card : ℤ) = Fintype.card (Fin n) - 1 := by
    rw [hT0, Finset.card_image_of_injective _ (fun i j h => Sym2.congr_right.mp h),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    have : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    omega
  have hT0sp : (DoublingMST.completeGraph n).IsSpanningTree T0 :=
    (isSpanningTree_iff_card (DoublingMST.completeGraph n) T0 hconn).mpr hT0card
  have hM : DoublingMST.mstWeight u = (n : ℝ) - 1 := by
    unfold DoublingMST.mstWeight
    have hset : {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
        DoublingMST.treeWeight u T = w} = {(n : ℝ) - 1} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, hT, rfl⟩; exact htw T hT
      · rintro rfl; exact ⟨T0, hT0sp, htw T0 hT0sp⟩
    rw [hset, csInf_singleton]
  refine ⟨hmet, hM, hK, ?_⟩
  rw [hM, hK]; ring
