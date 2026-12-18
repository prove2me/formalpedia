-- Prove2me | solution 1 for ExpSchoolChoice.section_4_1_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:39:09.67449+00:00
-- url     : https://prove2.me/submissions/77d61981-43dd-416b-9d86-2f66ea3e1804

import Theorems.hex_29.hex_7f.Thm_ExpSchoolChoice_appendixA_table20
import Theorems.hex_f5.hex_04.Thm_ExpSchoolChoice_footnote_3
import Theorems.hex_6c.hex_3d.Thm_ExpSchoolChoice_footnote_10

open ExpSchoolChoice SchoolChoice.TTC
set_option maxRecDepth 8192

private def price : Fin 7 → ℕ := ![2,3,1,1,2,0,2]
private def cost (P : Fin 18 → Pref (Fin 7)) (i : Fin 18) (s : Fin 7) :=
  rk (P i) s + price s

private theorem certificate (P : Fin 18 → Pref (Fin 7)) (μ : Fin 18 → Fin 7)
    (hm : IsMatching marketCap μ) (full : ∑ i, price (μ i) = ∑ s, marketCap s * price s)
    (best : ∀ i s, cost P i (μ i) ≤ cost P i s) :
    μ ∈ rmSet marketCap P ∧ ∀ ν ∈ rmSet marketCap P, ∀ i, cost P i (ν i) = cost P i (μ i) := by
  have bound (ν : Fin 18 → Fin 7) (h : IsMatching marketCap ν) :
      ∑ i, price (ν i) ≤ ∑ i, price (μ i) := by
    rw [full, ← Finset.sum_fiberwise' Finset.univ ν price]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (h s)
  constructor
  · refine ⟨hm, ?_⟩
    rintro ⟨ν, h, hlt⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => best i (ν i))
    simp only [cost, Finset.sum_add_distrib] at hs
    exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_right (hs.trans (Nat.add_le_add_left (bound ν h) _))) hlt
  · intro ν hv i
    by_contra! hne
    have hi := lt_of_le_of_ne (best i (ν i)) (Ne.symm hne)
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => best j (ν j)) ⟨i, Finset.mem_univ _, hi⟩
    simp only [cost, Finset.sum_add_distrib] at hs
    apply hv.2
    exact ⟨μ, hm, Nat.lt_of_add_lt_add_right (lt_of_lt_of_le hs (Nat.add_le_add_left (bound ν hv.1) _))⟩

private def reportList : Fin 7 → Fin 7 := ![0,1,6,4,2,3,5]
private def report := prefOfList reportList (by decide)
private def changed := Function.update marketPref 0 report
private def newMu : Fin 18 → Fin 7 := ![0,3,2,1,0,2,1,6,0,4,1,3,4,1,0,5,6,5]

private theorem manipulation : RMProfitablyManipulable marketCap marketPref := by
  have c := certificate changed newMu (by unfold IsMatching; decide +kernel) (by decide +kernel) (by decide +kernel)
  have onlyTop : ∀ s, cost changed 0 s = cost changed 0 (newMu 0) → s = 0 := by decide +kernel
  refine ⟨0, report, ?_, newMu, c.1, marketMuRM, appendixA_table20.2.2.1, ?_⟩
  · intro μ hμ ν _
    rw [onlyTop _ (c.2 μ hμ 0)]
    exact (show ∀ s, marketPref 0 0 ≤ marketPref 0 s by decide +kernel) _
  · decide +kernel

private theorem unstable (μ : Fin 18 → Fin 7) (hm : μ ∈ rmSet marketCap marketPref) :
    ¬ IsStable marketCap marketPref marketPri μ := by
  have c := certificate marketPref marketMuRM (by unfold IsMatching; decide +kernel) (by decide +kernel) (by decide +kernel)
  have h := c.2 μ hm
  have prefer : ∀ s, cost marketPref 5 s = cost marketPref 5 (marketMuRM 5) →
      marketPref 5 1 < marketPref 5 s := by decide +kernel
  have lower : ∀ j, cost marketPref j 1 = cost marketPref j (marketMuRM j) →
      marketPri 1 5 < marketPri 1 j := by decide +kernel
  intro stable
  apply stable 5 1
  refine ⟨prefer _ (h 5), ?_⟩
  by_cases occ : ∃ j, μ j = 1
  · obtain ⟨j, hj⟩ := occ
    exact Or.inr ⟨j, hj, lower j (hj ▸ h j)⟩
  · left
    have empty : (Finset.univ.filter fun j => μ j = 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun j _ hj => occ ⟨j,hj⟩
    rw [empty]; decide

private def counted (μ : Fin 18 → Fin 7) := Finset.univ.filter fun i =>
  ∃ s, marketPref i s < marketPref i (μ i) ∧
    ((Finset.univ.filter fun j => μ j = s).card < marketCap s ∨
    ∃ j, μ j = s ∧ marketPri s i < marketPri s j)

private theorem counts (μ : Fin 18 → Fin 7) : envyStudents marketCap marketPref marketPri μ = counted μ := by
  classical
  unfold envyStudents counted
  apply Finset.filter_congr
  intro i _
  rfl

theorem solution :
    (∃ μD : Fin 18 → Fin 7, da marketCap marketPref marketPri = (fun i => some (μD i)) ∧
      averageRank marketPref μD = 49 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μD⌋ = 272 ∧
      ¬ IsParetoEfficient marketCap marketPref μD ∧
      (envyStudents marketCap marketPref marketPri μD).card = 0) ∧
    (∃ μE : Fin 18 → Fin 7, eada marketCap marketPref marketPri = (fun i => some (μE i)) ∧
      averageRank marketPref μE = 44 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μE⌋ = 244 ∧
      IsParetoEfficient marketCap marketPref μE ∧
      (envyStudents marketCap marketPref marketPri μE).card = 2) ∧
    (∀ μ ∈ rmSet marketCap marketPref,
      averageRank marketPref μ = 30 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μ⌋ = 166 ∧
      IsParetoEfficient marketCap marketPref μ ∧
      ¬ IsStable marketCap marketPref marketPri μ) ∧
    marketMuRM ∈ rmSet marketCap marketPref ∧
    (envyStudents marketCap marketPref marketPri marketMuRM).card = 8 ∧
    ProfitablyManipulable (fun P => eada marketCap P marketPri) marketPref ∧
    RMProfitablyManipulable marketCap marketPref := by
  obtain ⟨hd, he, hr, _, hdp, _, _, _, _, hda, _, hep, _, _, _, _, hea, _⟩ := appendixA_table20
  refine ⟨⟨marketMuDA, hd, hda, ?_, hdp, ?_⟩, ⟨marketMuEADA, he, hea, ?_, hep, ?_⟩, ?_, hr, ?_, ?_, manipulation⟩
  · rw [hda]; norm_num
  · rw [counts]; decide +kernel
  · rw [hea]; norm_num
  · rw [counts]; decide +kernel
  · intro μ hm
    have le1 : totalRank marketPref μ ≤ totalRank marketPref marketMuRM :=
      Nat.le_of_not_gt (fun h => hm.2 ⟨_,hr.1,h⟩)
    have le2 : totalRank marketPref marketMuRM ≤ totalRank marketPref μ :=
      Nat.le_of_not_gt (fun h => hr.2 ⟨_,hm.1,h⟩)
    have avg : averageRank marketPref μ = 30/18 := by
      unfold averageRank
      rw [le_antisymm le1 le2]
      decide +kernel
    exact ⟨avg, by rw [avg]; norm_num, footnote_3.1 _ _ _ _ _ hm.1 hm.2, unstable μ hm⟩
  · rw [counts]; decide +kernel
  · exact ⟨6, footnote10Report, 0, 2, footnote_10.1, footnote_10.2.2.1, by decide +kernel⟩
