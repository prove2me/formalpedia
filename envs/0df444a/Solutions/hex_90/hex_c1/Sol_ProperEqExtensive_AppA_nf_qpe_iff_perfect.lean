-- Prove2me | solution 1 for ProperEqExtensive.AppA.nf_qpe_iff_perfect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:49:15.382701+00:00
-- url     : https://prove2.me/submissions/7955e187-bd20-4e88-8cf5-7dba17fa6016

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

open Filter Topology

namespace ProperEqExtensive.NFQ

open ProperEqExtensive

lemma mem_acts (a : ℕ) (σ : Fin (a + 2)) (j : Fin 1) : σ ∈ (nfTFDP a).acts j ↔ σ ≠ 0 := by
  simp [TFDP.acts, Subsingleton.elim j 0]

lemma sum_acts (a : ℕ) (j : Fin 1) (f : Fin (a + 2) → ℝ) :
    ∑ σ ∈ (nfTFDP a).acts j, f σ = ∑ c : Fin (a + 1), f c.succ := by
  have : (nfTFDP a).acts j = Finset.univ.filter (fun σ : Fin (a + 2) => σ ≠ 0) := by
    ext σ; rw [mem_acts]; simp
  rw [this, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma seqPoly_iff (a : ℕ) (x : Fin (a + 2) → ℝ) :
    x ∈ (nfTFDP a).seqPoly ↔ x 0 = 1 ∧ ∑ c : Fin (a + 1), x c.succ = 1 ∧ ∀ σ, 0 ≤ x σ := by
  constructor
  · rintro ⟨h0, hf, hn⟩
    have := hf 0
    rw [sum_acts] at this
    exact ⟨h0, by rw [← this]; exact h0, hn⟩
  · rintro ⟨h0, hs, hn⟩
    refine ⟨h0, fun j => ?_, hn⟩
    rw [sum_acts]
    show x 0 = _
    rw [h0, hs]

lemma ustar_leaf (a : ℕ) (v : Fin (a + 2) → ℝ) (b : Fin (a + 1)) :
    (nfTFDP a).ustar v b.succ = v 0 + v b.succ := by
  have hval : ∀ x ∈ (nfTFDP a).seqPoly, x b.succ = 1 → ip v x = v 0 + v b.succ := by
    intro x hx hb
    obtain ⟨h0, hs, hn⟩ := (seqPoly_iff a x).1 hx
    have hz : ∀ c, c ≠ b → x c.succ = 0 := by
      intro c hc
      have h2 : x c.succ + x b.succ ≤ ∑ c : Fin (a + 1), x c.succ := by
        rw [← Finset.sum_pair (f := fun c : Fin (a + 1) => x c.succ) hc]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hn _)
      have := hn c.succ
      linarith
    unfold ip
    rw [Fin.sum_univ_succ, h0, Finset.sum_eq_single b (fun c _ hc => by rw [hz c hc, mul_zero])
      (fun h => absurd (Finset.mem_univ b) h), hb]
    ring
  let p : Fin (a + 2) → ℝ := fun σ => if σ = 0 ∨ σ = b.succ then 1 else 0
  have hp : p ∈ (nfTFDP a).seqPoly := by
    rw [seqPoly_iff]
    refine ⟨by simp [p], ?_, fun σ => by simp only [p]; split_ifs <;> norm_num⟩
    rw [Finset.sum_eq_single b]
    · simp [p]
    · intro c _ hc; simp [p, Fin.succ_ne_zero, hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hpb : p b.succ = 1 := by simp [p]
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, ⟨hp, hpb⟩, hval p hp hpb⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hb⟩, rfl⟩
  exact (hval x hx hb).le


lemma list_filter_sum {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map (fun t => if p t then f t else 0)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.filter_cons]
    split_ifs with h <;> simp [h, ih]

section game
variable (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)

/-- The sequence-form profile `(1, π_i)` of a mixed profile `π`. -/
def lift (π : ∀ i, Fin (a i + 1) → ℝ) : (nfEFG n a u).Profile :=
  fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)

lemma uvec_gen (x : (nfEFG n a u).Profile) (i : Fin n) (σ : Fin (a i + 2)) :
    (nfEFG n a u).uvec i x σ = ∑ s : (∀ j, Fin (a j + 1)),
      if (s i).succ = σ then (u i s : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (s j).succ else 0 := by
  unfold EFG.uvec
  simp only [nfEFG]
  rw [List.filter_map, List.map_map, list_filter_sum, Finset.sum_map_toList]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [Function.comp]

lemma uvec_zero (x : (nfEFG n a u).Profile) (i : Fin n) : (nfEFG n a u).uvec i x 0 = 0 := by
  rw [uvec_gen]
  apply Finset.sum_eq_zero
  intro s _
  simp [Fin.succ_ne_zero]

lemma uvec_succ (π : ∀ i, Fin (a i + 1) → ℝ) (i : Fin n) (b : Fin (a i + 1)) :
    (nfEFG n a u).uvec i (lift n a u π) b.succ = ∑ s : (∀ j, Fin (a j + 1)),
      if s i = b then (u i s : ℝ) * ∏ j ∈ Finset.univ.erase i, π j (s j) else 0 := by
  rw [uvec_gen]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Fin.succ_inj, lift, Fin.cons_succ]

lemma devUtil_eq (π : ∀ i, Fin (a i + 1) → ℝ) (i : Fin n) (b : Fin (a i + 1)) :
    (nfGame n a u).devUtil i b π = ∑ s : (∀ j, Fin (a j + 1)),
      if s i = b then (u i s : ℝ) * ∏ j ∈ Finset.univ.erase i, π j (s j) else 0 := by
  classical
  unfold NFGame.devUtil NFGame.expUtil
  refine Finset.sum_nbij' id id (by simp) (by simp) (by simp) (by simp) (fun s _ => ?_)
  simp only [id]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl (g := fun j => π j (s j))
    (fun j hj => by
      rw [@Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _
        (Finset.ne_of_mem_erase hj)]),
    @Function.update_self _ _ (fun a b => Classical.propDecidable (a = b))]
  have hP : ∏ j ∈ Finset.univ.erase i, π j (s j) =
      ∏ j ∈ @Finset.erase _ (instDecidableEqFin n) Finset.univ i, π j (s j) :=
    Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
  unfold pureMixed
  by_cases h1 : s i = b
  · simp only [h1, if_true, one_mul]
    rw [mul_comm]
  · simp [h1]

lemma ustar_lift (π : ∀ i, Fin (a i + 1) → ℝ) (i : Fin n) (b : Fin (a i + 1)) :
    (nfTFDP (a i)).ustar ((nfEFG n a u).uvec i (lift n a u π)) b.succ =
      (nfGame n a u).devUtil i b π := by
  rw [ustar_leaf, uvec_zero, uvec_succ, devUtil_eq, zero_add]

lemma qp_iff (π : ∀ i, Fin (a i + 1) → ℝ) (ε : ℝ) (i : Fin n) :
    (nfTFDP (a i)).IsQuasiPerfectBR ((nfEFG n a u).uvec i (lift n a u π)) ε (lift n a u π i) ↔
      (nfGame n a u).IsEpsPerfectBR ε i π := by
  have hx0 : lift n a u π i 0 = 1 := by simp [lift]
  have hxs : ∀ c, lift n a u π i c.succ = π i c := by intro c; simp [lift]
  constructor
  · rintro ⟨hX, hpos, hq⟩
    obtain ⟨_, hs, _⟩ := (seqPoly_iff (a i) _).1 hX
    simp only [hxs] at hs
    refine ⟨⟨fun c => by rw [← hxs]; exact hpos _, hs⟩, fun b b' hlt => ?_⟩
    rw [← ustar_lift, ← ustar_lift] at hlt
    have := hq 0 b.succ ((mem_acts _ _ _).2 (Fin.succ_ne_zero _)) b'.succ
      ((mem_acts _ _ _).2 (Fin.succ_ne_zero _)) hlt
    rw [hxs] at this
    have hp0 : (nfTFDP (a i)).parent 0 = 0 := rfl
    rw [hp0, hx0, mul_one] at this
    exact this
  · rintro ⟨⟨hpos, hs⟩, hc⟩
    have hpos' : ∀ σ, 0 < lift n a u π i σ := by
      intro σ
      refine Fin.cases ?_ (fun c => ?_) σ
      · rw [hx0]; norm_num
      · rw [hxs]; exact hpos c
    refine ⟨(seqPoly_iff (a i) _).2 ⟨hx0, by simp only [hxs]; exact hs, fun σ => (hpos' σ).le⟩,
      hpos', fun j σ hσ σ' hσ' hlt => ?_⟩
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 ((mem_acts _ _ _).1 hσ)
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.2 ((mem_acts _ _ _).1 hσ')
    rw [ustar_lift, ustar_lift] at hlt
    have hp0 : (nfTFDP (a i)).parent j = 0 := rfl
    rw [hp0, hx0, mul_one, hxs]
    exact hc c c' hlt

lemma lift_tendsto {πt : ℕ → ∀ i, Fin (a i + 1) → ℝ} {π : ∀ i, Fin (a i + 1) → ℝ}
    (h : Filter.Tendsto πt Filter.atTop (𝓝 π)) :
    Filter.Tendsto (fun t => lift n a u (πt t)) Filter.atTop (𝓝 (lift n a u π)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun σ => ?_
  refine Fin.cases ?_ (fun c => ?_) σ
  · simp [lift]
  · simp only [lift, Fin.cons_succ]
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) c

theorem nf_qpe_iff_perfect' (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsPerfectEq π ↔
      (nfEFG n a u).IsQuasiPerfectEq (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) := by
  change _ ↔ (nfEFG n a u).IsQuasiPerfectEq (lift n a u π)
  constructor
  · rintro ⟨πt, εt, hpos, hε, hπ, hpe⟩
    exact ⟨fun t => lift n a u (πt t), εt, hpos, hε, lift_tendsto n a u hπ,
      fun t i => (qp_iff n a u (πt t) (εt t) i).2 (hpe t i)⟩
  · rintro ⟨xt, εt, hpos, hε, hx, hqp⟩
    let πt : ℕ → ∀ i, Fin (a i + 1) → ℝ := fun t i c => xt t i c.succ
    have hxt : ∀ t, xt t = lift n a u (πt t) := by
      intro t
      funext i σ
      refine Fin.cases ?_ (fun c => ?_) σ
      · have := ((hqp t i).1).1
        simp only [lift, Fin.cons_zero]
        exact this
      · simp [lift, πt]
    refine ⟨πt, εt, hpos, hε, ?_, fun t i => ?_⟩
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun c => ?_
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) c.succ
      simpa [lift, πt] using this
    · have h := hqp t i
      rw [hxt t] at h
      exact (qp_iff n a u (πt t) (εt t) i).1 h

end game

end ProperEqExtensive.NFQ

open ProperEqExtensive in
theorem solution (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsPerfectEq π ↔
      (nfEFG n a u).IsQuasiPerfectEq (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) :=
  ProperEqExtensive.NFQ.nf_qpe_iff_perfect' n a u π
