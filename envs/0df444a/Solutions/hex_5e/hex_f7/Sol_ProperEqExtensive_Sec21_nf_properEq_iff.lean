-- Prove2me | solution 1 for ProperEqExtensive.Sec21.nf_properEq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:54:48.324883+00:00
-- url     : https://prove2.me/submissions/a890bfe8-cdac-49de-b808-a24c09b1ea56

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

section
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
end

section
open Filter Topology Classical

namespace ProperEqExtensive.NFP

open ProperEqExtensive

section relabel

variable {ι : Type} [Fintype ι] {S S' : ι → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (S' i)]
  (G : NFGame ι S) (G' : NFGame ι S') (e : ∀ i, S i ≃ S' i)
  (hu : ∀ i (s : ∀ j, S j), G'.u i (fun j => e j (s j)) = G.u i s)

/-- Transport of a mixed profile along the relabelings. -/
def tr (π : ∀ i, S i → ℝ) : ∀ i, S' i → ℝ := fun j c => π j ((e j).symm c)

include hu in
lemma relabel_expUtil (π : ∀ i, S i → ℝ) (i : ι) :
    G'.expUtil i (tr e π) = G.expUtil i π := by
  unfold NFGame.expUtil
  symm
  apply Finset.sum_nbij' (fun s j => e j (s j)) (fun s' j => (e j).symm (s' j))
    (by simp) (by simp) (by intro s _; funext j; simp) (by intro s _; funext j; simp)
  intro s _
  simp [tr, hu]

lemma relabel_update (π : ∀ i, S i → ℝ) (i : ι) (b : S i) :
    Function.update (tr e π) i (pureMixed (e i b)) = tr e (Function.update π i (pureMixed b)) := by
  funext j c
  by_cases h : j = i
  · subst h
    simp only [tr, Function.update_self, pureMixed]
    by_cases hc : c = e j b
    · subst hc; simp
    · have : (e j).symm c ≠ b := by
        intro h'; apply hc; rw [← h']; simp
      simp [hc, this]
  · simp only [tr, Function.update_of_ne h]

include hu in
lemma relabel_devUtil (π : ∀ i, S i → ℝ) (i : ι) (b : S i) :
    G'.devUtil i (e i b) (tr e π) = G.devUtil i b π := by
  unfold NFGame.devUtil
  rw [relabel_update]
  exact relabel_expUtil G G' e hu _ i

include hu in
lemma relabel_properBR (π : ∀ i, S i → ℝ) (ε : ℝ) (i : ι) :
    G'.IsEpsProperBR ε i (tr e π) ↔ G.IsEpsProperBR ε i π := by
  unfold NFGame.IsEpsProperBR IsFullyMixed
  have hsum : ∑ c, tr e π i c = ∑ b, π i b := by
    simp only [tr]
    exact Equiv.sum_comp (e i).symm (π i)
  rw [hsum]
  constructor
  · rintro ⟨⟨hpos, hs⟩, hc⟩
    refine ⟨⟨fun b => by simpa [tr] using hpos (e i b), hs⟩, fun b b' hlt => ?_⟩
    rw [← relabel_devUtil G G' e hu, ← relabel_devUtil G G' e hu] at hlt
    simpa [tr] using hc _ _ hlt
  · rintro ⟨⟨hpos, hs⟩, hc⟩
    refine ⟨⟨fun c => hpos _, hs⟩, fun c c' hlt => ?_⟩
    have h1 : c = e i ((e i).symm c) := by simp
    have h2 : c' = e i ((e i).symm c') := by simp
    rw [h1, h2, relabel_devUtil G G' e hu, relabel_devUtil G G' e hu] at hlt
    exact hc _ _ hlt

lemma tr_tendsto {πt : ℕ → ∀ i, S i → ℝ} {π : ∀ i, S i → ℝ} (h : Tendsto πt atTop (𝓝 π)) :
    Tendsto (fun t => tr e (πt t)) atTop (𝓝 (tr e π)) := by
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun c => ?_
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _

include hu in
lemma relabel_properEq (π : ∀ i, S i → ℝ) : G'.IsProperEq (tr e π) ↔ G.IsProperEq π := by
  constructor
  · rintro ⟨πt', εt, hpos, hε, hπ, hpe⟩
    let πt : ℕ → ∀ i, S i → ℝ := fun t j b => πt' t j (e j b)
    have hback : ∀ t, πt' t = tr e (πt t) := by
      intro t; funext j c; simp [tr, πt]
    refine ⟨πt, εt, hpos, hε, ?_, fun t i => ?_⟩
    · refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun b => ?_
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ j) (e j b)
      simpa [tr, πt] using this
    · have := hpe t i
      rw [hback t] at this
      exact (relabel_properBR G G' e hu _ _ i).1 this
  · rintro ⟨πt, εt, hpos, hε, hπ, hpe⟩
    exact ⟨fun t => tr e (πt t), εt, hpos, hε, tr_tendsto e hπ,
      fun t i => (relabel_properBR G G' e hu _ _ i).2 (hpe t i)⟩

end relabel

end ProperEqExtensive.NFP
end

section
open Filter Topology Classical

namespace ProperEqExtensive.NFP

open ProperEqExtensive NFQ

/-- The pure strategy playing action `b`: `e_∅ + e_{b⁺}`. -/
def vert (a : ℕ) (b : Fin (a + 1)) : Fin (a + 2) → ℝ := fun σ => if σ = 0 ∨ σ = b.succ then 1 else 0

lemma vert_zero (a : ℕ) (b : Fin (a + 1)) : vert a b 0 = 1 := by simp [vert]

lemma vert_succ (a : ℕ) (b c : Fin (a + 1)) : vert a b c.succ = if c = b then 1 else 0 := by
  simp [vert, Fin.succ_ne_zero, Fin.succ_inj]

lemma vert_mem (a : ℕ) (b : Fin (a + 1)) : vert a b ∈ (nfTFDP a).pure := by
  unfold TFDP.pure
  refine Finset.mem_image.2 ⟨fun σ => decide (σ = 0 ∨ σ = b.succ), ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : (nfTFDP a).toReal (fun σ => decide (σ = 0 ∨ σ = b.succ)) = vert a b := by
      funext σ; simp [TFDP.toReal, vert]
    rw [this, seqPoly_iff]
    refine ⟨vert_zero a b, ?_, fun σ => by simp only [vert]; split_ifs <;> norm_num⟩
    simp only [vert_succ]
    simp
  · funext σ; simp [TFDP.toReal, vert]

lemma mem_pure (a : ℕ) (v : Fin (a + 2) → ℝ) (hv : v ∈ (nfTFDP a).pure) : ∃ b, v = vert a b := by
  unfold TFDP.pure at hv
  obtain ⟨bv, hbv, rfl⟩ := Finset.mem_image.1 hv
  have hX := (Finset.mem_filter.1 hbv).2
  obtain ⟨h0, hs, hn⟩ := (seqPoly_iff a _).1 hX
  have h01 : ∀ σ, (nfTFDP a).toReal bv σ = 0 ∨ (nfTFDP a).toReal bv σ = 1 := by
    intro σ; simp only [TFDP.toReal]; split_ifs <;> simp
  obtain ⟨c, hc⟩ : ∃ c : Fin (a + 1), (nfTFDP a).toReal bv c.succ = 1 := by
    by_contra hno
    push_neg at hno
    have : ∑ c : Fin (a + 1), (nfTFDP a).toReal bv c.succ = 0 :=
      Finset.sum_eq_zero (fun c _ => (h01 c.succ).resolve_right (hno c))
    linarith
  refine ⟨c, funext fun σ => ?_⟩
  refine Fin.cases ?_ (fun c' => ?_) σ
  · rw [h0, vert_zero]
  · rw [vert_succ]
    split_ifs with h
    · rw [h, hc]
    · have h2 : (nfTFDP a).toReal bv c'.succ + (nfTFDP a).toReal bv c.succ ≤
          ∑ c : Fin (a + 1), (nfTFDP a).toReal bv c.succ := by
        rw [← Finset.sum_pair (f := fun c : Fin (a + 1) => (nfTFDP a).toReal bv c.succ) h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn _)
      have := hn c'.succ
      linarith

lemma vert_inj (a : ℕ) : Function.Injective (vert a) := by
  intro b b' h
  have := congrFun h b.succ
  rw [vert_succ, vert_succ] at this
  by_contra hne
  simp [Ne.symm hne] at this
  exact hne this

/-- Actions of player `i` ↔ pure sequence-form strategies of `nfTFDP (a i)`. -/
noncomputable def eqv (a : ℕ) : Fin (a + 1) ≃ ↥((nfTFDP a).pure) :=
  Equiv.ofBijective (fun b => ⟨vert a b, vert_mem a b⟩)
    ⟨fun b b' h => vert_inj a (congrArg Subtype.val h),
     fun v => by obtain ⟨b, hb⟩ := mem_pure a v.1 v.2; exact ⟨b, Subtype.ext hb.symm⟩⟩

lemma eqv_val (a : ℕ) (b : Fin (a + 1)) : ((eqv a b : ↥((nfTFDP a).pure)) : Fin (a + 2) → ℝ) = vert a b :=
  rfl

section game
variable (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)

/-- The relabeling as equivalences onto the vertex sets of the polytope game. -/
noncomputable def E : ∀ j, Fin (a j + 1) ≃ ↥((nfEFG n a u).toVGame.V j) := fun j => eqv (a j)

lemma hu (i : Fin n) (s : ∀ j, Fin (a j + 1)) :
    (nfEFG n a u).toVGame.toNF.u i (fun j => E n a u j (s j)) = (nfGame n a u).u i s := by
  show (nfEFG n a u).U i (fun j => vert (a j) (s j)) = (u i s : ℝ)
  unfold EFG.U
  simp only [nfEFG]
  rw [List.map_map, Finset.sum_map_toList]
  rw [Finset.sum_eq_single s]
  · simp [vert_succ]
  · intro s0 _ hs0
    obtain ⟨j, hj⟩ : ∃ j, s0 j ≠ s j := by
      by_contra h; push_neg at h; exact hs0 (funext h)
    simp only [Function.comp]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [vert_succ, if_neg hj]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma expect_succ (ρ : ∀ i, Fin (a i + 1) → ℝ) (i : Fin n) (c : Fin (a i + 1)) :
    (nfEFG n a u).toVGame.expect (tr (E n a u) ρ) i c.succ = ρ i c := by
  unfold VGame.expect
  rw [Finset.sum_apply]
  rw [← Equiv.sum_comp (E n a u i)]
  simp only [tr, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  show ∑ b, ρ i b * vert (a i) b c.succ = ρ i c
  simp [vert_succ]

lemma expect_zero (ρ : ∀ i, Fin (a i + 1) → ℝ) (i : Fin n) :
    (nfEFG n a u).toVGame.expect (tr (E n a u) ρ) i 0 = ∑ b, ρ i b := by
  unfold VGame.expect
  rw [Finset.sum_apply]
  rw [← Equiv.sum_comp (E n a u i)]
  simp only [tr, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  show ∑ b, ρ i b * vert (a i) b 0 = _
  simp [vert_zero]

theorem nf_properEq_iff' (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsProperEq π ↔
      (nfEFG n a u).IsNFProperEqPoint (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) := by
  have hrel := relabel_properEq (nfGame n a u) ((nfEFG n a u).toVGame.toNF)
    (E n a u) (hu n a u)
  constructor
  · intro hP
    have hsum : ∀ i, ∑ b, π i b = 1 := by
      obtain ⟨πt, εt, _, _, hπ, hpe⟩ := hP
      intro i
      have hlim : Tendsto (fun t => ∑ b, πt t i b) atTop (𝓝 (∑ b, π i b)) :=
        tendsto_finset_sum _ (fun b _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ i) b)
      have hone : ∀ t, ∑ b, πt t i b = 1 := fun t => (hpe t i).1.2
      exact tendsto_nhds_unique hlim (by simp [hone])
    refine ⟨tr (E n a u) π, (hrel π).2 hP, fun i => ?_⟩
    funext σ
    refine Fin.cases ?_ (fun c => ?_) σ
    · rw [expect_zero, hsum]; simp
    · rw [expect_succ]; simp
  · rintro ⟨π', hP', hx⟩
    let ρ : ∀ i, Fin (a i + 1) → ℝ := fun j b => π' j (E n a u j b)
    have hπ' : π' = tr (E n a u) ρ := by
      funext j c; simp [tr, ρ]
    have hρ : ρ = π := by
      funext i c
      have := congrFun (hx i) c.succ
      rw [hπ', expect_succ] at this
      simpa using this.symm
    rw [hπ', hρ] at hP'
    exact (hrel π).1 hP'

end game

end ProperEqExtensive.NFP
end

open ProperEqExtensive in
theorem solution (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsProperEq π ↔
      (nfEFG n a u).IsNFProperEqPoint (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) :=
  ProperEqExtensive.NFP.nf_properEq_iff' n a u π
