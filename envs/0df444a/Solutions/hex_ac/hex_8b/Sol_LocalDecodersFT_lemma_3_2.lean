-- Prove2me | solution 1 for LocalDecodersFT.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:58:21.730504+00:00
-- url     : https://prove2.me/submissions/552d545a-c9d9-4b2e-ac73-a46e42f17f97

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

open LocalDecodersFT

private lemma vma_intCast_le {L : ℕ} (n : ℤ) : ((n : ZMod L).valMinAbs).natAbs ≤ n.natAbs := by
  rcases L with _ | L
  · rfl
  · exact ZMod.natAbs_min_of_le_div_two (L + 1) _ _ (by rw [ZMod.coe_valMinAbs])
      (ZMod.natAbs_valMinAbs_le _)

private lemma tdist_comm' {D L : ℕ} (x y : Site D L) : tdist x y = tdist y x := by
  unfold tdist
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

private lemma tdist_triangle' {D L : ℕ} (x y z : Site D L) :
    tdist x z ≤ tdist x y + tdist y z := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := ZMod.natAbs_valMinAbs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

private lemma tdist_shift' {D L : ℕ} (y : Site D L) (n : Fin D → ℤ) :
    tdist y (shift y n) ≤ l1norm n := by
  unfold tdist shift l1norm
  apply Finset.sum_le_sum
  intro i _
  rw [show y i - (y i + (n i : ZMod L)) = ((-n i : ℤ) : ZMod L) by push_cast; ring]
  exact (vma_intCast_le _).trans (by rw [Int.natAbs_neg])

private lemma shift_zero' {D L : ℕ} (y : Site D L) : shift y 0 = y := by
  funext i; simp [shift]

theorem solution {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (x : Site D L) (r : ℝ) (hr : 0 ≤ r) (E : Qb D L ne → ZMod 2)
    (hE : CARule.SuppIn E (ball x r)) (t : ℕ) :
    let v : ℕ := max A.range (A.code.d0 + A.d1)
    (∀ y, (A.traj E t y).m ≠ 0 → y ∈ ball x (r + A.code.d0 + v * t)) ∧
    CARule.SuppIn (A.corr E t) (ball x (r + A.code.d0 + v * t)) ∧
    (∀ y, (A.traj E t y).s ≠ 0 → y ∈ ball x (r + A.code.d0 + v * t)) := by
  intro v
  have hRv : A.range ≤ v := le_max_left _ _
  have hdv : A.code.d0 + A.d1 ≤ v := le_max_right _ _
  have hmono : ∀ (y : Site D L) (a b : ℝ), a ≤ b → y ∈ ball x a → y ∈ ball x b :=
    fun y a b hab hy => le_trans hy hab
  have hnear : ∀ (y z : Site D L) (ρ : ℝ) (k : ℕ), z ∈ ball x ρ → tdist z y ≤ k →
      y ∈ ball x (ρ + k) := by
    intro y z ρ k hz hzy
    show (tdist x y : ℝ) ≤ ρ + k
    have h1 := tdist_triangle' x z y
    have h2 : (tdist x y : ℝ) ≤ tdist x z + tdist z y := by exact_mod_cast h1
    have h3 : (tdist z y : ℝ) ≤ k := by exact_mod_cast hzy
    have h4 : (tdist x z : ℝ) ≤ ρ := hz
    linarith
  have hsynd : ∀ (u : Qb D L ne → ZMod 2) (y : Site D L), A.code.synd u y ≠ 0 →
      ∃ nj ∈ A.code.P, u (shift y nj.1, nj.2) ≠ 0 := by
    intro u y h
    unfold TICode.synd at h
    obtain ⟨nj, hnj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨nj, hnj, hne⟩
  have hback : ∀ (y : Site D L) (n : Fin D → ℤ), tdist (shift y n) y ≤ l1norm n := by
    intro y n; rw [tdist_comm']; exact tdist_shift' y n
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro y hy; exfalso; apply hy; simp [CARule.traj, CARule.initCfg]
    · intro qb hqb; exfalso; apply hqb; simp [CARule.corr, CARule.traj, CARule.initCfg]
    · intro y hy
      have hy' : A.code.synd E y ≠ 0 := hy
      obtain ⟨nj, hnj, hne⟩ := hsynd E y hy'
      have hz : shift y nj.1 ∈ ball x r := hE (shift y nj.1, nj.2) hne
      have h := hnear y (shift y nj.1) r A.code.d0 hz
        ((hback y nj.1).trans (A.code.local_check nj hnj))
      simpa using h
  | succ t ih =>
    obtain ⟨ihm, ihe, ihs⟩ := ih
    set ρ : ℝ := r + A.code.d0 + v * t with hρ
    have hρ' : r + (A.code.d0 : ℝ) + (v : ℝ) * ((t + 1 : ℕ) : ℝ) = ρ + v := by
      rw [hρ]; push_cast; ring
    have hv0 : (0 : ℝ) ≤ v := by positivity
    rw [hρ']
    refine ⟨?_, ?_, ?_⟩
    · -- messages
      intro y hy
      by_contra hout
      apply hy
      show (A.rule fun n => A.traj E t (shift y n)).m = 0
      apply hA.trivial_messages
      · rw [shift_zero']
        by_contra h0
        exact hout (hmono y ρ (ρ + v) (by linarith) (ihm y h0))
      · intro n hn
        have hnR : l1norm n ≤ v := (Finset.le_sup hn).trans hRv
        have hfar : ∀ z ∈ ball x ρ, tdist z y ≤ l1norm n → y ∈ ball x (ρ + v) := by
          intro z hz hzy
          have h := hnear y z ρ (l1norm n) hz hzy
          exact hmono y _ _ (by have : ((l1norm n : ℕ) : ℝ) ≤ v := by exact_mod_cast hnR
                                linarith) h
        constructor
        · by_contra hs
          exact hout (hfar _ (ihs _ hs) (hback y n))
        · by_contra hm
          exact hout (hfar _ (ihm _ hm) (hback y n))
    · -- corrections
      intro qb hqb
      have hqb' : (A.traj E (t + 1) qb.1).e qb.2 ≠ 0 := hqb
      by_cases heq : (A.traj E (t + 1) qb.1).e qb.2 = (A.traj E t qb.1).e qb.2
      · rw [heq] at hqb'
        exact hmono _ ρ (ρ + v) (by linarith) (ihe qb hqb')
      · obtain ⟨y', hy'd, hy's⟩ := hA.defect_gated E t qb.1 qb.2 heq
        have hy'b : y' ∈ ball x ρ := ihs y' (by rw [hy's]; exact one_ne_zero)
        have h := hnear qb.1 y' ρ A.d1 hy'b (by rw [tdist_comm']; exact hy'd)
        exact hmono _ _ _ (by have : ((A.d1 : ℕ) : ℝ) ≤ v := by exact_mod_cast (by omega : A.d1 ≤ v)
                              linarith) h
    · -- syndromes
      intro y hy
      by_cases h0 : (A.traj E t y).s = 0
      · have e1 := hA.syndrome_consistent E (t + 1) y
        have e0 := hA.syndrome_consistent E t y
        rw [e1] at hy
        rw [e0] at h0
        have hdiff : A.code.synd (A.corr E (t + 1) - A.corr E t) y ≠ 0 := by
          intro hc
          apply hy
          have : A.code.synd (E + A.corr E (t + 1)) y =
              A.code.synd (E + A.corr E t) y + A.code.synd (A.corr E (t + 1) - A.corr E t) y := by
            unfold TICode.synd
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun nj _ => ?_)
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
          rw [this, h0, hc, add_zero]
        obtain ⟨nj, hnj, hne⟩ := hsynd _ y hdiff
        have hne' : (A.traj E (t + 1) (shift y nj.1)).e nj.2 ≠ (A.traj E t (shift y nj.1)).e nj.2 := by
          intro hc
          apply hne
          simp only [Pi.sub_apply, CARule.corr]
          rw [hc, sub_self]
        obtain ⟨y', hy'd, hy's⟩ := hA.defect_gated E t (shift y nj.1) nj.2 hne'
        have hy'b : y' ∈ ball x ρ := ihs y' (by rw [hy's]; exact one_ne_zero)
        have h1 := hnear (shift y nj.1) y' ρ A.d1 hy'b (by rw [tdist_comm']; exact hy'd)
        have h2 := hnear y (shift y nj.1) (ρ + A.d1) A.code.d0 h1
          ((hback y nj.1).trans (A.code.local_check nj hnj))
        exact hmono _ _ _ (by
          have : ((A.code.d0 + A.d1 : ℕ) : ℝ) ≤ v := by exact_mod_cast hdv
          push_cast at this
          linarith) h2
      · exact hmono _ ρ (ρ + v) (by linarith) (ihs y h0)
