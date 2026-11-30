-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.ls_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:37.112993+00:00
-- url     : https://prove2.me/submissions/819b0b9e-a7bf-4c48-86a7-8433dcf3c17e

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.LSProof
open FacilityIncompatibilities.UniformMatroid.LS
variable {n' : ℕ} (M : Matroid (Fin n')) (a b : ℕ)
theorem step_mid (pr : Par) (it c u : ℕ) (mv : Bool) (cur : Cur) (X : List Bool)
    (sp : List ℕ × List ℕ) (hu : u + 1 < pr.n) :
    stepM M a b (pr, (it, c, u, mv, false), cur, (X, sp)) =
      (pr, (it, c, u + 1, mv, false), cur, (X, evalStep M pr X sp u)) := by
  have hu' : u < pr.n := by omega
  simp [stepM, ansM, queries, macroStep, evalStep, hu, hu']
theorem step_last (pr : Par) (it c u : ℕ) (mv : Bool) (cur : Cur) (X : List Bool)
    (sp : List ℕ × List ℕ) (hu : ¬ u + 1 < pr.n) :
    stepM M a b (pr, (it, c, u, mv, false), cur, (X, sp)) =
      (pr, finalize a b pr (it, c, u, mv, false) cur X
        (if u < pr.n then (evalStep M pr X sp u).1 else sp.1)) := by
  by_cases h : u < pr.n
  · simp [stepM, ansM, queries, macroStep, evalStep, hu, h]
  · simp [stepM, macroStep, hu, h]
theorem phase_iter (pr : Par) (it c : ℕ) (mv : Bool) (cur : Cur) (X : List Bool)
    (sp0 : List ℕ × List ℕ) : ∀ k, k ≤ pr.n - 1 →
    (stepM M a b)^[k] (pr, (it, c, 0, mv, false), cur, (X, sp0)) =
      (pr, (it, c, k, mv, false), cur, (X, (List.range k).foldl (evalStep M pr X) sp0)) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), step_mid M a b pr it c k mv cur X _ (by omega)]
    simp [List.range_succ, List.foldl_append]
theorem phase (pr : Par) (it c : ℕ) (mv : Bool) (cur : Cur) (X : List Bool) :
    (stepM M a b)^[pr.n - 1 + 1]
        (pr, (it, c, 0, mv, false), cur, (X, List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)) =
      (pr, finalize a b pr (it, c, pr.n - 1, mv, false) cur X (evalCand M pr X).1) ∧
    ∀ k ≤ pr.n - 1, isDone ((stepM M a b)^[k]
        (pr, (it, c, 0, mv, false), cur, (X, List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))) = false := by
  constructor
  · rw [Function.iterate_succ_apply', phase_iter M a b pr it c mv cur X _ _ le_rfl,
      step_last M a b pr it c _ mv cur X _ (by omega)]
    congr 2
    unfold evalCand
    rcases Nat.eq_zero_or_pos pr.n with h | h
    · simp [h]
    · have hr : List.range pr.n = List.range (pr.n - 1) ++ [pr.n - 1] := by
        rw [← List.range_succ]; congr 1; omega
      rw [if_pos (by omega), hr]
      simp [List.foldl_append]
  · intro k hk
    rw [phase_iter M a b pr it c mv cur X _ k hk]
    rfl
theorem fin_norm (pr : Par) (it c u : ℕ) (mv d : Bool) (cur : Cur) (X : List Bool) (sig : List ℕ)
    (hc : c < pr.m) :
    finalize a b pr (it, c, u, mv, d) cur X sig =
      (if c + 1 < pr.m then
        ((it, c + 1, 0, mv || (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)), false),
          (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur),
          (toggle pr.m (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur).1 (c + 1),
            List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))
      else if (!(mv || (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1))) ||
          decide (pr.Niter ≤ it + 1)) = true then
        ((it, c + 1, 0, mv || (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)), true),
          (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur),
          (toggle pr.m (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur).1 (c + 1),
            List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))
      else ((it + 1, 0, 0, false, false),
          (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur),
          (toggle pr.m (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur).1 0,
            List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))) := by
  have hne : c ≠ pr.m := by omega
  simp only [finalize, hne, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]
theorem fin_init (pr : Par) (it u : ℕ) (mv d : Bool) (cur : Cur) (X : List Bool) (sig : List ℕ) :
    finalize a b pr (it, pr.m, u, mv, d) cur X sig =
      (if 0 < pr.m then
        ((it, 0, 0, false, false),
          (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur),
          (toggle pr.m (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur).1 0,
            List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))
      else
        ((it, 0, 0, false, true),
          (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur),
          (toggle pr.m (if (feasSig pr sig && decide (pr.K * score a b pr X sig < (pr.K - 1) * cur.2.1)) = true
            then (X, score a b pr X sig, sig) else cur).1 0,
            List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))) := by
  simp only [finalize, decide_true, Bool.not_true, Bool.false_and, if_true, Bool.not_false, Bool.true_or]
theorem toggle_length (m : ℕ) (S : List Bool) (c : ℕ) : (toggle m S c).length = m := by
  simp [toggle]
theorem two_pow_le (j : ℕ) : ∀ k, j ^ k * (j + k) ≤ (j + 1) ^ k * j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.zero_le (j ^ k), Nat.zero_le j]
theorem two_mul_pow_le (K : ℕ) (hK : 1 ≤ K) : 2 * (K - 1) ^ K ≤ K ^ K := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · have h1 := two_pow_le j (j + 1)
    have h2 : 2 * j ^ (j + 1) * j ≤ (j + 1) ^ (j + 1) * j := by nlinarith [Nat.zero_le (j ^ (j+1))]
    exact Nat.le_of_mul_le_mul_right h2 h
theorem score_zero_of_acc (K L Sinf s acc : ℕ) (hK : 2 ≤ K) (hL : Sinf < 2 ^ L) (hacc : K * L ≤ acc)
    (h : s * K ^ acc ≤ (K - 1) ^ acc * Sinf) : s = 0 := by
  by_contra hs
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
  have h1 : K ^ acc ≤ (K - 1) ^ acc * Sinf := le_trans (by nlinarith [Nat.zero_le (K ^ acc)]) h
  obtain ⟨r, rfl⟩ : ∃ r, acc = K * L + r := ⟨acc - K * L, by omega⟩
  have h2 : 2 ^ L * (K - 1) ^ (K * L) ≤ K ^ (K * L) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pow_le K (by omega)) L
  have h3 : (K - 1) ^ r ≤ K ^ r := Nat.pow_le_pow_left (by omega) r
  have hpos : 0 < (K - 1) ^ (K * L) := pow_pos (by omega) _
  rw [pow_add, pow_add] at h1
  have h4 : (K - 1) ^ (K * L) * Sinf < 2 ^ L * (K - 1) ^ (K * L) := by
    rw [mul_comm (2 ^ L)]; exact Nat.mul_lt_mul_of_pos_left hL hpos
  have h5 : K ^ (K * L) * K ^ r ≤ (K - 1) ^ (K * L) * K ^ r * Sinf := by
    calc K ^ (K * L) * K ^ r ≤ (K - 1) ^ (K * L) * (K - 1) ^ r * Sinf := h1
      _ ≤ (K - 1) ^ (K * L) * K ^ r * Sinf := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ h3
  have hKr : 0 < K ^ r := pow_pos (by omega) _
  have h6 : K ^ (K * L) ≤ (K - 1) ^ (K * L) * Sinf := by
    have : K ^ (K * L) * K ^ r ≤ ((K - 1) ^ (K * L) * Sinf) * K ^ r := by
      calc _ ≤ _ := h5
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hKr
  omega
noncomputable def sc (pr : Par) (S : List Bool) : ℕ := score a b pr S (evalCand M pr S).1
def Rej (pr : Par) (S : List Bool) (c : ℕ) : Prop :=
  feasSig pr (evalCand M pr (toggle pr.m S c)).1 = false ∨
    (pr.K - 1) * sc M a b pr S ≤ pr.K * sc M a b pr (toggle pr.m S c)
noncomputable def cst (pr : Par) (it c : ℕ) (mv : Bool) (S : List Bool) : MS :=
  (pr, (it, c, 0, mv, false), (S, sc M a b pr S, (evalCand M pr S).1),
    (toggle pr.m S c, List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))
theorem compose_nd (f : MS → MS) (x : MS) (E N : ℕ)
    (hpre : ∀ k < E, isDone (f^[k] x) = false) (hN : ∀ k < N, isDone (f^[k] (f^[E] x)) = false) :
    ∀ k < N + E, isDone (f^[k] x) = false := by
  intro k hk
  by_cases h : k < E
  · exact hpre k h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + E := ⟨k - E, by omega⟩
    rw [Function.iterate_add_apply]
    exact hN j (by omega)
def FinalOK (pr : Par) (st : MS) : Prop :=
  isDone st = true ∧ st.1 = pr ∧ ∃ S', st.2.2.1 = (S', sc M a b pr S', (evalCand M pr S').1) ∧
    S'.length = pr.m ∧ feasSig pr (evalCand M pr S').1 = true ∧ ∀ c' < pr.m, Rej M a b pr S' c'
theorem run_from (pr : Par) (hK : 2 ≤ pr.K) (hNiter : pr.K * Nat.size pr.Sinf < pr.Niter) :
    ∀ μ it c mv S acc, c < pr.m → S.length = pr.m → feasSig pr (evalCand M pr S).1 = true →
      acc ≤ pr.K * Nat.size pr.Sinf →
      sc M a b pr S * pr.K ^ acc ≤ (pr.K - 1) ^ acc * pr.Sinf →
      it + (if mv then 1 else 0) + 1 ≤ acc →
      (mv = false → ∀ c' < c, Rej M a b pr S c') →
      pr.m * (pr.K * Nat.size pr.Sinf + 1 - it) - c ≤ μ →
      ∃ N ≤ (pr.n - 1 + 1) * (pr.m * (pr.K * Nat.size pr.Sinf + 1 - it) - c),
        (∀ k < N, isDone ((stepM M a b)^[k] (cst M a b pr it c mv S)) = false) ∧
        FinalOK M a b pr ((stepM M a b)^[N] (cst M a b pr it c mv S)) := by
  intro μ
  induction μ with
  | zero =>
    intro it c mv S acc hc _ _ hacc _ hit _ hμ
    have hB : 1 ≤ pr.K * Nat.size pr.Sinf + 1 - it := by split_ifs at hit <;> omega
    have := Nat.le_mul_of_pos_right pr.m hB
    omega
  | succ μ ih =>
    intro it c mv S acc hc hSl hSf hacc hsc hit hrej hμ
    set KL := pr.K * Nat.size pr.Sinf with hKL
    set E := pr.n - 1 + 1 with hE
    obtain ⟨hph, hpre⟩ := phase M a b pr it c mv (S, sc M a b pr S, (evalCand M pr S).1) (toggle pr.m S c)
    have hpre' : ∀ k < E, isDone ((stepM M a b)^[k] (cst M a b pr it c mv S)) = false :=
      fun k hk => hpre k (by omega)
    have hst : (stepM M a b)^[E] (cst M a b pr it c mv S) = _ := hph
    rw [fin_norm a b pr _ _ _ _ _ _ _ _ hc] at hst
    set X := toggle pr.m S c with hX
    have hXl : X.length = pr.m := toggle_length _ _ _
    have hcurS : (S, sc M a b pr S, (evalCand M pr S).1).2.1 = sc M a b pr S := rfl
    rw [hcurS] at hst
    set imp := (feasSig pr (evalCand M pr X).1 &&
      decide (pr.K * score a b pr X (evalCand M pr X).1 < (pr.K - 1) * sc M a b pr S)) with himp
    have hscX : score a b pr X (evalCand M pr X).1 = sc M a b pr X := rfl
    obtain ⟨S', acc', hcur', hS'l, hS'f, hacc', hsc', hit', hrej'⟩ : ∃ S' acc',
        (if imp = true then (X, score a b pr X (evalCand M pr X).1, (evalCand M pr X).1)
          else (S, sc M a b pr S, (evalCand M pr S).1)) = (S', sc M a b pr S', (evalCand M pr S').1) ∧
        S'.length = pr.m ∧ feasSig pr (evalCand M pr S').1 = true ∧ acc' ≤ KL ∧
        sc M a b pr S' * pr.K ^ acc' ≤ (pr.K - 1) ^ acc' * pr.Sinf ∧
        it + (if (mv || imp) then 1 else 0) + 1 ≤ acc' ∧
        ((mv || imp) = false → ∀ c' < c + 1, Rej M a b pr S' c') := by
      by_cases hi : imp = true
      · have hi' := hi
        rw [himp, Bool.and_eq_true, decide_eq_true_iff] at hi'
        obtain ⟨hf, hlt⟩ := hi'
        rw [hscX] at hlt
        have hpos : 0 < sc M a b pr S := by
          rcases Nat.eq_zero_or_pos (sc M a b pr S) with h | h
          · rw [h] at hlt; omega
          · exact h
        have haccKL : acc < KL := by
          by_contra hh
          have := score_zero_of_acc pr.K (Nat.size pr.Sinf) pr.Sinf (sc M a b pr S) acc hK
            (Nat.lt_size_self _) (by omega) hsc
          omega
        refine ⟨X, acc + 1, by rw [if_pos hi]; rfl, hXl, hf, by omega, ?_, ?_, ?_⟩
        · have h1 : sc M a b pr X * pr.K ≤ (pr.K - 1) * sc M a b pr S := by
            rw [mul_comm]; exact hlt.le
          calc sc M a b pr X * pr.K ^ (acc + 1) = (sc M a b pr X * pr.K) * pr.K ^ acc := by ring
            _ ≤ ((pr.K - 1) * sc M a b pr S) * pr.K ^ acc := Nat.mul_le_mul_right _ h1
            _ = (pr.K - 1) * (sc M a b pr S * pr.K ^ acc) := by ring
            _ ≤ (pr.K - 1) * ((pr.K - 1) ^ acc * pr.Sinf) := Nat.mul_le_mul_left _ hsc
            _ = (pr.K - 1) ^ (acc + 1) * pr.Sinf := by ring
        · rw [hi, Bool.or_true, if_pos rfl]; split_ifs at hit <;> omega
        · rw [hi, Bool.or_true]; intro h; exact absurd h (by simp)
      · have hi' : imp = false := by simpa using hi
        refine ⟨S, acc, by rw [if_neg hi], hSl, hSf, hacc, hsc, ?_, ?_⟩
        · rw [hi', Bool.or_false]; exact hit
        · rw [hi', Bool.or_false]
          intro hmv c' hc'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with h | h
          · exact hrej hmv c' h
          · subst h
            unfold Rej
            rw [himp, Bool.and_eq_false_iff] at hi'
            rcases hi' with h1 | h1
            · exact Or.inl h1
            · right
              rw [decide_eq_false_iff_not, not_lt] at h1
              rw [← hX, ← hscX]; exact h1
    rw [hcur'] at hst
    have hB : 1 ≤ KL + 1 - it := by omega
    set P := pr.m * (KL + 1 - it) with hP
    have hmP : pr.m ≤ P := Nat.le_mul_of_pos_right pr.m hB
    by_cases hc1 : c + 1 < pr.m
    · rw [if_pos hc1] at hst
      have hst' : (stepM M a b)^[E] (cst M a b pr it c mv S) = cst M a b pr it (c + 1) (mv || imp) S' := by
        rw [hst]; rfl
      obtain ⟨N', hN', hnd, hfin⟩ := ih it (c + 1) (mv || imp) S' acc' hc1 hS'l hS'f hacc' hsc' hit' hrej'
        (by omega)
      refine ⟨N' + E, ?_, compose_nd _ _ E N' hpre' (by rw [hst']; exact hnd), ?_⟩
      · have : P - c = (P - (c + 1)) + 1 := by omega
        rw [← hP] at hN'
        rw [this, Nat.mul_succ]
        generalize E * (P - (c + 1)) = Q at hN' ⊢
        omega
      · rw [Function.iterate_add_apply, hst']; exact hfin
    · rw [if_neg hc1] at hst
      have hcm : c + 1 = pr.m := by omega
      by_cases hmv : (mv || imp) = true
      · have hit2 : it + 2 ≤ KL := by rw [hmv, if_pos rfl] at hit'; omega
        have hn : ¬ ((!(mv || imp) || decide (pr.Niter ≤ it + 1)) = true) := by
          rw [hmv]; simp; omega
        rw [if_neg hn] at hst
        have hst' : (stepM M a b)^[E] (cst M a b pr it c mv S) = cst M a b pr (it + 1) 0 false S' := by
          rw [hst]; rfl
        have hD : KL + 1 - it = (KL - it) + 1 := by omega
        have hD' : KL + 1 - (it + 1) = KL - it := by omega
        have hPe : P = pr.m * (KL - it) + pr.m := by rw [hP, hD, Nat.mul_succ]
        obtain ⟨N', hN', hnd, hfin⟩ := ih (it + 1) 0 false S' acc' (by omega) hS'l hS'f hacc' hsc'
          (by rw [hmv, if_pos rfl] at hit'; simp; omega) (fun _ c' h => absurd h (by omega))
          (by rw [hD']; omega)
        refine ⟨N' + E, ?_, compose_nd _ _ E N' hpre' (by rw [hst']; exact hnd), ?_⟩
        · rw [hD'] at hN'
          have : P - c = pr.m * (KL - it) + 1 := by omega
          rw [this, Nat.mul_succ]
          rw [Nat.sub_zero] at hN'
          generalize E * (pr.m * (KL - it)) = Q at hN' ⊢
          omega
        · rw [Function.iterate_add_apply, hst']; exact hfin
      · have hmv' : (mv || imp) = false := by simpa using hmv
        have hn : (!(mv || imp) || decide (pr.Niter ≤ it + 1)) = true := by rw [hmv']; rfl
        rw [if_pos hn] at hst
        refine ⟨E, ?_, hpre', ?_⟩
        · have : 1 ≤ P - c := by omega
          calc E = E * 1 := (mul_one E).symm
            _ ≤ E * (P - c) := Nat.mul_le_mul_left _ this
        · rw [hst]
          refine ⟨rfl, rfl, S', rfl, hS'l, hS'f, ?_⟩
          intro c' hc'
          exact hrej' hmv' c' (by omega)
end FacilityIncompatibilities.UniformMatroid.LS.LSProof
namespace FacilityIncompatibilities.UniformMatroid.LS
theorem ls_spec (a b Kc n m : ℕ) {n' : ℕ} (M : Matroid (Fin n')) (dist : List ℕ) (F0 : ℕ)
    (hKc : 2 ≤ Kc)
    (hinit : feasSig (initMS a b Kc n m dist F0).1
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 = true ∧
      score a b (initMS a b Kc n m dist F0).1 (List.replicate m true)
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 ≤
          b * dist.sum + a * F0 * m) :
    ∃ Nd ≤ Nmacro (initMS a b Kc n m dist F0).1,
      (∀ k < Nd, isDone ((stepM M a b)^[k] (initMS a b Kc n m dist F0)) = false) ∧
      isDone ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)) = true ∧
      ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).1 = (initMS a b Kc n m dist F0).1 ∧
      ∃ S : List Bool, ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).2.2.1 =
          (S, score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1,
            (evalCand M (initMS a b Kc n m dist F0).1 S).1) ∧
        S.length = m ∧
        feasSig (initMS a b Kc n m dist F0).1 (evalCand M (initMS a b Kc n m dist F0).1 S).1 = true ∧
        ∀ c < m,
          feasSig (initMS a b Kc n m dist F0).1
              (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 = false ∨
            ((initMS a b Kc n m dist F0).1.K - 1) *
                score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1 ≤
              (initMS a b Kc n m dist F0).1.K *
                score a b (initMS a b Kc n m dist F0).1 (toggle m S c)
                  (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 := by
  set pr := (initMS a b Kc n m dist F0).1 with hpr
  set U := List.replicate m true with hU
  have hpn : pr.n = n := rfl
  have hpm : pr.m = m := rfl
  have hpK : pr.K = Kc * (m + 1) := rfl
  have hpS : pr.Sinf = 2 * (b * dist.sum + a * F0 * m) + 1 := rfl
  have hpN : pr.Niter = pr.K * (Nat.size pr.Sinf + 1) + 2 := rfl
  have hK : 2 ≤ pr.K := by rw [hpK]; nlinarith
  have hst0 : initMS a b Kc n m dist F0 = (pr, (0, pr.m, 0, false, false), (U, pr.Sinf, []),
      (U, List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)) := rfl
  obtain ⟨hph, hpre⟩ := LSProof.phase M a b pr 0 pr.m false (U, pr.Sinf, []) U
  rw [LSProof.fin_init] at hph
  obtain ⟨hf0, hs0⟩ := hinit
  have himp : (feasSig pr (evalCand M pr U).1 &&
      decide (pr.K * score a b pr U (evalCand M pr U).1 < (pr.K - 1) * (U, pr.Sinf, ([] : List ℕ)).2.1)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨hf0, ?_⟩
    show pr.K * score a b pr U (evalCand M pr U).1 < (pr.K - 1) * pr.Sinf
    rw [hpS]
    obtain ⟨k, hk⟩ : ∃ k, pr.K = k + 2 := ⟨pr.K - 2, by omega⟩
    rw [hk, show k + 2 - 1 = k + 1 by omega]
    have := Nat.mul_le_mul_left (k + 2) hs0
    nlinarith
  rw [if_pos himp] at hph
  set E := pr.n - 1 + 1 with hE
  have hpre' : ∀ k < E, isDone ((stepM M a b)^[k] (initMS a b Kc n m dist F0)) = false :=
    fun k hk => by rw [hst0]; exact hpre k (by omega)
  have hph' := hph
  rw [← hst0] at hph'
  have hEle : E ≤ n + 1 := by omega
  set KL := pr.K * Nat.size pr.Sinf with hKL
  have hSinf : 0 < pr.Sinf := by rw [hpS]; omega
  have hKL1 : 1 ≤ KL := by
    have := Nat.size_pos.mpr hSinf
    nlinarith
  have hKLN : KL < pr.Niter := by rw [hpN]; nlinarith
  have hNm : Nmacro pr = (pr.Niter + 1) * (pr.m + 1) * (pr.n + 1) := rfl
  by_cases hm0 : 0 < pr.m
  · rw [if_pos hm0] at hph'
    have hcst : (stepM M a b)^[E] (initMS a b Kc n m dist F0) = LSProof.cst M a b pr 0 0 false U := by
      rw [hph']; rfl
    obtain ⟨N', hN', hnd, hfin⟩ := LSProof.run_from M a b pr hK hKLN (pr.m * (KL + 1 - 0) - 0) 0 0 false U 1
      hm0 (by simp [hU, hpm]) hf0 hKL1
      (by
        have h1 : pr.K * score a b pr U (evalCand M pr U).1 < (pr.K - 1) * pr.Sinf := by
          have := himp; rw [Bool.and_eq_true, decide_eq_true_iff] at this; exact this.2
        show score a b pr U (evalCand M pr U).1 * pr.K ^ 1 ≤ (pr.K - 1) ^ 1 * pr.Sinf
        rw [pow_one, pow_one, mul_comm]; exact h1.le)
      (by simp) (fun _ c h => absurd h (by omega)) le_rfl
    obtain ⟨hd, hp1, S', hS', hS'l, hS'f, hrej⟩ := hfin
    refine ⟨N' + E, ?_, LSProof.compose_nd _ _ E N' hpre' (by rw [hcst]; exact hnd), ?_, ?_, S', ?_,
      hS'l.trans hpm, hS'f, ?_⟩
    · rw [hNm]
      simp only [Nat.sub_zero] at hN'
      have h1 : N' + E ≤ E * (pr.m * (KL + 1) + 1) := by
        rw [Nat.mul_succ]
        generalize E * (pr.m * (KL + 1)) = Q at hN' ⊢
        omega
      have h2 : pr.m * (KL + 1) + 1 ≤ (pr.Niter + 1) * (pr.m + 1) := by nlinarith
      calc N' + E ≤ E * (pr.m * (KL + 1) + 1) := h1
        _ ≤ (pr.n + 1) * ((pr.Niter + 1) * (pr.m + 1)) := Nat.mul_le_mul (by omega) h2
        _ = (pr.Niter + 1) * (pr.m + 1) * (pr.n + 1) := by ring
    · rw [Function.iterate_add_apply, hcst]; exact hd
    · rw [Function.iterate_add_apply, hcst]; exact hp1
    · rw [Function.iterate_add_apply, hcst]; exact hS'
    · intro c hc
      exact hrej c (by rw [hpm]; exact hc)
  · rw [if_neg hm0] at hph'
    have hm : m = 0 := by omega
    refine ⟨E, ?_, hpre', ?_, ?_, U, ?_, by simp [hU], hf0, fun c hc => absurd hc (by omega)⟩
    · rw [hNm]
      calc E ≤ n + 1 := hEle
        _ = 1 * 1 * (n + 1) := by ring
        _ ≤ (pr.Niter + 1) * (pr.m + 1) * (pr.n + 1) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    · rw [hph']; rfl
    · rw [hph']
    · rw [hph']
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (a b Kc n m : ℕ) {n' : ℕ} (M : Matroid (Fin n')) (dist : List ℕ) (F0 : ℕ)
    (hKc : 2 ≤ Kc)
    (hinit : feasSig (initMS a b Kc n m dist F0).1
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 = true ∧
      score a b (initMS a b Kc n m dist F0).1 (List.replicate m true)
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 ≤
          b * dist.sum + a * F0 * m) :
    ∃ Nd ≤ Nmacro (initMS a b Kc n m dist F0).1,
      (∀ k < Nd, isDone ((stepM M a b)^[k] (initMS a b Kc n m dist F0)) = false) ∧
      isDone ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)) = true ∧
      ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).1 = (initMS a b Kc n m dist F0).1 ∧
      ∃ S : List Bool, ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).2.2.1 =
          (S, score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1,
            (evalCand M (initMS a b Kc n m dist F0).1 S).1) ∧
        S.length = m ∧
        feasSig (initMS a b Kc n m dist F0).1 (evalCand M (initMS a b Kc n m dist F0).1 S).1 = true ∧
        ∀ c < m,
          feasSig (initMS a b Kc n m dist F0).1
              (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 = false ∨
            ((initMS a b Kc n m dist F0).1.K - 1) *
                score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1 ≤
              (initMS a b Kc n m dist F0).1.K *
                score a b (initMS a b Kc n m dist F0).1 (toggle m S c)
                  (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 := by
  apply FacilityIncompatibilities.UniformMatroid.LS.ls_spec <;> assumption
