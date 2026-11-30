-- Prove2me | solution 1 for PaceSSSP517.Certified.certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:19.284495+00:00
-- url     : https://prove2.me/submissions/00b21acb-f118-4c7b-87dc-9004cf03035b

import Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
namespace PaceSSSP517.Certified
theorem cert_edist_mono {n : ℕ} (G : WeightedGraph n) {K K' : Finset (Edge n)} (h : K ⊆ K')
    (u v : Fin n) : edistance G K' u v ≤ edistance G K u v := by
  unfold edistance
  refine le_iInf₂ (fun p hp => ?_)
  exact iInf₂_le p ⟨hp.1, hp.2.1, List.IsChain.imp (fun a b hab => h hab) hp.2.2⟩
theorem cert_conn_mono {n : ℕ} {K K' : Finset (Edge n)} (h : K ⊆ K') (hc : Connected K) :
    Connected K' := by
  intro u v
  obtain ⟨p, hp⟩ := hc u v
  exact ⟨p, hp.1, hp.2.1, List.IsChain.imp (fun a b hab => h hab) hp.2.2⟩
theorem cert_abs_edge {n : ℕ} (d : Fin n → ℝ) (a b : Fin n) :
    |d (edge a b).1 - d (edge a b).2| = |d a - d b| := by
  unfold edge; split_ifs <;> simp [abs_sub_comm]
theorem cert_walk {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (D : Fin n → ℝ) (c : ℝ)
    (hg : ∀ a b, Adj K a b → D b - D a ≤ c * G.weight (edge a b)) :
    ∀ (p : List (Fin n)) (u v : Fin n), IsWalk K u v p → D v - D u ≤ c * pathCost G p := by
  intro p
  induction p with
  | nil => intro u v h; simp [IsWalk] at h
  | cons a rest ih =>
    intro u v h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2; simp [pathCost]
    | cons b rest' =>
      have hab : Adj K a b := (List.isChain_cons_cons.mp h3).1
      have hch : (b :: rest').IsChain (Adj K) := (List.isChain_cons_cons.mp h3).2
      have hlast : (b :: rest').getLast? = some v := by
        rw [List.getLast?_cons_cons] at h2; exact h2
      have := ih b v ⟨rfl, hlast, hch⟩
      have hpc : pathCost G (a :: b :: rest') = G.weight (edge a b) + pathCost G (b :: rest') := by
        simp [pathCost]
      rw [hpc, mul_add]
      have := hg a b hab
      linarith
theorem cert_jump {n : ℕ} (G : WeightedGraph n) (d : Fin n → ℝ) (e : Edge n) (he : 0 < G.weight e) :
    |d e.1 - d e.2| ≤ G.weight e * (1 + jump G d e) := by
  unfold jump
  rw [mul_add, mul_one, mul_div_cancel₀ _ he.ne']
  have := le_max_left (|d e.1 - d e.2| - G.weight e) 0
  linarith
theorem cert_profile_eq {n : ℕ} (ts : List (Round n)) (j : ℕ) :
    profile ts j = (roundAt ts j).d := by
  unfold profile roundAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[j - 1]? <;> rfl
theorem cert_round_at {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (L : List (Finset (Edge n))) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ L.length) :
    let a' := trajectory G H s₀ k ε (L.take (j - 1))
    let K' := roundGraph G H a' (L.getD (j - 1) ∅)
    (roundAt (trajectory G H s₀ k ε L).rounds j).d = localProfile G K' s₀ ∧
    (roundAt (trajectory G H s₀ k ε L).rounds j).tree = shortestTree G K' s₀ ∧
    (roundAt (trajectory G H s₀ k ε L).rounds j).tree ⊆
      pinned G (trajectory G H s₀ k ε (L.take j)) := by
  intro a' K'
  obtain ⟨T1, T2, T3, T4, -⟩ := traj_structure2 G H s₀ k ε L
  obtain ⟨t', hadv, -, htd, httree, -⟩ := advance_spec G H s₀ k ε a' (L.getD (j - 1) ∅)
  have hj' : j - 1 < L.length := by omega
  have e3 := T3 (j - 1) hj'
  have hjj : j - 1 + 1 = j := by omega
  rw [hjj] at e3
  have e2 := T2 j hj
  have hlen : a'.rounds.length = j - 1 := by
    have := (traj_structure2 G H s₀ k ε (L.take (j - 1))).1
    rw [this, List.length_take]; omega
  have hrounds : (trajectory G H s₀ k ε L).rounds.take j = a'.rounds ++ [t'] := by
    rw [← e2, e3, hadv]
  have hR : roundAt (trajectory G H s₀ k ε L).rounds j = t' := by
    unfold roundAt
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_take_of_lt (j := j) (by omega), hrounds,
      ← hlen, List.getElem?_concat_length]
    rfl
  have e4 := T4 (j - 1) hj'
  rw [hjj] at e4
  refine ⟨by rw [hR, htd], by rw [hR, httree], ?_⟩
  rw [e4]
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution
    (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (a : State n) (ha : PreHistory G H s₀ k ε a)
    (F : Finset (Edge n)) (hF : F ⊆ G.edges) :
    let b := advance G H s₀ k ε a F
    let r := a.rounds.length + 1
    let t := roundAt b.rounds r
    (violatingWeight G a t.d = 0 →
      (∀ x, t.d x = distance G G.edges s₀ x) ∧ IsShortestTree G G.edges s₀ t.tree) ∧
    (∀ S : Finset ℕ, S.Nonempty → S ⊆ past r → ∀ x : Fin n,
      t.d x ≤ windowAverage b.rounds S x ∧
      windowAverage b.rounds S x ≤ (1 + kappa G b.rounds S) * distance G G.edges s₀ x) := by
  intro b r t
  obtain ⟨Fs, -, rfl, -⟩ := ha
  set traj := fun (L : List (Finset (Edge n))) => trajectory G H s₀ k ε L with htraj
  set Fs' := Fs ++ [F] with hFs'
  have hb : b = trajectory G H s₀ k ε Fs' := by
    simp only [b, hFs', trajectory, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlenFs : (trajectory G H s₀ k ε Fs).rounds.length = Fs.length :=
    (traj_structure2 G H s₀ k ε Fs).1
  have hr : r = Fs'.length := by simp [r, hlenFs, hFs']
  have hHE : H ⊆ G.edges := hH.1
  have hHc : Connected H := hH.2.1
  have hKsub : ∀ (a' : State n) (L : List (Finset (Edge n))), a' = trajectory G H s₀ k ε L →
      ∀ F', roundGraph G H a' F' ⊆ G.edges ∧ Connected (roundGraph G H a' F') := by
    intro a' L ha' F'
    have hp : pinned G a' ⊆ G.edges := by
      rw [ha']; exact (traj_structure2 G H s₀ k ε L).2.2.2.2.2.1 hHE hHc
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [roundGraph, Finset.mem_union, Finset.mem_inter] at he
      rcases he with (h | h) | h
      · exact hHE h
      · exact hp h
      · exact h.2
    · refine cert_conn_mono ?_ hHc
      intro e he; simp [roundGraph, he]
  set Kr := roundGraph G H (trajectory G H s₀ k ε Fs) F with hKr
  have hTakeR : Fs'.take (r - 1) = Fs := by
    rw [hr, hFs']; simp
  have hGetR : Fs'.getD (r - 1) ∅ = F := by
    rw [hr, hFs']; simp
  have hr1 : 1 ≤ r := by omega
  obtain ⟨htd, httree, -⟩ := cert_round_at G H s₀ k ε Fs' r hr1 (le_of_eq hr)
  simp only [hTakeR, hGetR] at htd httree
  have htd' : t.d = localProfile G Kr s₀ := by simp only [t, hb]; exact htd
  have httree' : t.tree = shortestTree G Kr s₀ := by simp only [t, hb]; exact httree
  obtain ⟨hKrE, hKrc⟩ := hKsub _ Fs rfl F
  obtain ⟨LE1, LE2, LE3, LE4, LE5⟩ := local_exact G Kr s₀ hKrE hKrc
  obtain ⟨GE1, -, -, -, -⟩ := local_exact G G.edges s₀ (subset_refl _) hG
  have hdge : ∀ x, distance G G.edges s₀ x ≤ t.d x := by
    intro x
    rw [htd', LE2]
    exact ENNReal.toReal_mono (LE1 s₀ x).1 (cert_edist_mono G hKrE s₀ x)
  refine ⟨?_, ?_⟩
  · 
    intro hW
    have hq : ∀ e, 1 ≤ edgeWeight G (trajectory G H s₀ k ε Fs) e :=
      (traj_structure2 G H s₀ k ε Fs).2.2.2.2.2.2.2.2.1
    have hempty : ∀ e ∈ G.edges, ¬ fails G t.d e := by
      intro e he hf
      have hmem : e ∈ violators G t.d := by
        simp only [violators, Finset.mem_filter]; exact ⟨he, hf⟩
      unfold violatingWeight at hW
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by linarith [hq e])).mp hW e hmem
      linarith [hq e]
    have hle : ∀ x, t.d x ≤ distance G G.edges s₀ x := by
      intro x
      obtain ⟨-, -, p, hp, hpc⟩ := GE1 s₀ x
      have := cert_walk G G.edges t.d 1 (fun a b hab => by
        have hnf := hempty _ hab
        unfold fails at hnf
        push Not at hnf
        rw [cert_abs_edge] at hnf
        have := (abs_le.mp hnf).1
        linarith) p s₀ x hp
      have h0 : t.d s₀ = 0 := by rw [htd']; exact LE3
      rw [h0, hpc] at this; linarith
    have hdeq : ∀ x, t.d x = distance G G.edges s₀ x := fun x => le_antisymm (hle x) (hdge x)
    refine ⟨hdeq, ?_⟩
    obtain ⟨T1, T2, T3, T4⟩ := LE5
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [httree']; exact T1.trans hKrE
    · rw [httree']; exact T2
    · rw [httree']; exact T3
    · intro x
      rw [httree', T4 x]
      have h1 : edistance G Kr s₀ x = ENNReal.ofReal (t.d x) := by
        rw [htd', LE2, distance, ENNReal.ofReal_toReal (LE1 s₀ x).1]
      rw [h1, hdeq x, distance, ENNReal.ofReal_toReal (GE1 s₀ x).1]
  · 
    intro S hS hSsub x
    have hround : ∀ j ∈ S, (∀ y, t.d y ≤ profile b.rounds j y) ∧ profile b.rounds j s₀ = 0 := by
      intro j hj
      have hj' := hSsub hj
      simp only [past, Finset.mem_Icc] at hj'
      obtain ⟨hjd, hjtree, hjpin⟩ := cert_round_at G H s₀ k ε Fs' j hj'.1 (by omega)
      set aj := trajectory G H s₀ k ε (Fs'.take (j - 1))
      set Kj := roundGraph G H aj (Fs'.getD (j - 1) ∅)
      obtain ⟨hKjE, hKjc⟩ := hKsub aj (Fs'.take (j - 1)) rfl (Fs'.getD (j - 1) ∅)
      obtain ⟨M1, M2, M3, M4, M5⟩ := local_exact G Kj s₀ hKjE hKjc
      rw [cert_profile_eq, hb, hjd]
      refine ⟨?_, M3⟩
      intro y
      have htsub : shortestTree G Kj s₀ ⊆ Kr := by
        intro e he
        rcases Nat.lt_or_ge j r with hlt | hge
        · have h1 := hjpin (hjtree ▸ he)
          have h2 := (traj_structure2 G H s₀ k ε Fs').2.2.2.2.1 j (r - 1) (by omega) h1
          rw [hTakeR] at h2
          simp [hKr, roundGraph, h2]
        · have hjr : j = r := by omega
          have hKK : Kj = Kr := by simp only [Kj, aj, hjr, hTakeR, hGetR, hKr]
          rw [hKK] at M5 he
          exact M5.1 he
      rw [htd', LE2, M2]
      have hfin : edistance G Kj s₀ y ≠ ⊤ := (M1 s₀ y).1
      apply ENNReal.toReal_mono hfin
      calc edistance G Kr s₀ y ≤ edistance G (shortestTree G Kj s₀) s₀ y :=
            cert_edist_mono G htsub s₀ y
        _ = edistance G Kj s₀ y := M5.2.2.2 y
    have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    refine ⟨?_, ?_⟩
    · unfold windowAverage
      rw [le_div_iff₀ hcard]
      calc t.d x * S.card = ∑ j ∈ S, t.d x := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ S, profile b.rounds j x :=
          Finset.sum_le_sum (fun j hj => (hround j hj).1 x)
    · unfold windowAverage
      rw [div_le_iff₀ hcard]
      set κ := kappa G b.rounds S with hκ
      have hκe : ∀ e ∈ G.edges, (∑ j ∈ S, jump G (profile b.rounds j) e) / S.card ≤ κ := by
        intro e he
        rw [hκ]; unfold kappa; dsimp only
        apply Finset.le_max'
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      obtain ⟨-, -, p, hp, hpc⟩ := GE1 s₀ x
      have hw := cert_walk G G.edges (fun y => ∑ j ∈ S, profile b.rounds j y)
        (S.card * (1 + κ)) (fun u v huv => by
          set e := edge u v
          have hwpos : 0 < G.weight e := G.positive e huv
          have h1 : (∑ j ∈ S, profile b.rounds j v) - ∑ j ∈ S, profile b.rounds j u ≤
              ∑ j ∈ S, G.weight e * (1 + jump G (profile b.rounds j) e) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_le_sum
            intro j _
            have := cert_jump G (profile b.rounds j) e hwpos
            rw [cert_abs_edge] at this
            have := (abs_le.mp this).1
            linarith
          have h2 : ∑ j ∈ S, G.weight e * (1 + jump G (profile b.rounds j) e) =
              G.weight e * (S.card + ∑ j ∈ S, jump G (profile b.rounds j) e) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h3 : ∑ j ∈ S, jump G (profile b.rounds j) e ≤ S.card * κ := by
            have := hκe e huv
            rw [div_le_iff₀ hcard] at this; linarith
          rw [h2] at h1
          have : G.weight e * (S.card + ∑ j ∈ S, jump G (profile b.rounds j) e) ≤
              G.weight e * (S.card + S.card * κ) :=
            mul_le_mul_of_nonneg_left (by linarith) hwpos.le
          nlinarith) p s₀ x hp
      have h0 : ∑ j ∈ S, profile b.rounds j s₀ = 0 :=
        Finset.sum_eq_zero (fun j hj => (hround j hj).2)
      simp only [h0, sub_zero] at hw
      rw [hpc] at hw
      linarith
