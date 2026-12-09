-- Prove2me | solution 1 for FullPathSCC.eq_A_11_shift
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:31:04.688363+00:00
-- url     : https://prove2.me/submissions/393e9999-9dbc-4016-b830-995bd2af7007

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility

open FullPathSCC Model

private lemma inBox_next_m7 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t < M.N) {x : State S} (hx : M.InBox x) {a : ℝ × ℝ}
    (ha : AdmissibleAction x a) (j : S) : M.InBox (M.next t x a j) :=
  ⟨hM.gK_mem t ht x.1 x.2.1 x.2.2 a.1 a.2 hx.1 hx.2 ha.1 ha.2,
   hM.gT_mem t ht x.1 x.2.1 a.2 hx.1 hx.2 ha.2⟩

private lemma trajectory_inBox_m7 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} {x : State S} (hx : M.InBox x) {π : Plan S} (hπ : M.PlanAdmissible t x π) :
    ∀ (n : ℕ), n ≤ M.N - t → ∀ ω : Fin n → S, M.InBox (M.trajectory t x π n ω) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact hx
  | succ n ih =>
    intro hn ω
    have hn' : n < M.N - t := Nat.lt_of_succ_le hn
    have htn : t + n < M.N := by omega
    exact inBox_next_m7 M hM htn (ih hn'.le (Fin.init ω))
      (hπ n hn' (Fin.init ω)) (ω (Fin.last n))

private lemma trajectory_cons_m7 {S : Type*} (M : Model S) (t : ℕ) (x : State S) (π : Plan S)
    (j : S) :
    ∀ (n : ℕ) (ω : Fin n → S),
      M.trajectory t x π (n + 1) (Fin.cons j ω) =
        M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) n ω := by
  intro n
  induction n with
  | zero =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.elim0 := Subsingleton.elim _ _
    simp [trajectory, hinit]
  | succ n ih =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.cons j (Fin.init ω) := by
      ext i; cases i using Fin.cases <;> simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ => S) j ω) (Fin.last (n + 1)) = ω (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have htime : t + (n + 1) = (t + 1) + n := by omega
    conv_lhs => unfold trajectory
    rw [hinit, hlast, ih (Fin.init ω), htime]
    rfl

private lemma planAdmissible_shift_m7 {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    {x : State S} {π : Plan S} (hπ : M.PlanAdmissible t x π) (j : S) :
    M.PlanAdmissible (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) := by
  intro n hn ω
  have h := hπ (n + 1) (by omega) (Fin.cons j ω)
  rwa [trajectory_cons_m7] at h

private def splitPathEquiv_m7 {S : Type*} {m d : ℕ} (h : m = d + 1) :
    (S × (Fin d → S)) ≃ (Fin m → S) where
  toFun p i := Fin.cons (α := fun _ => S) p.1 p.2 (i.cast h)
  invFun ω := (ω ⟨0, by omega⟩, fun i => ω ⟨i.1 + 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨j, ω'⟩
    ext
    · change Fin.cons (α := fun _ => S) j ω' 0 = j
      simp
    · rename_i i
      change Fin.cons (α := fun _ => S) j ω' i.succ = ω' i
      simp
  right_inv ω := by
    ext i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      change Fin.cons (α := fun _ => S) (ω ⟨0, by omega⟩) (fun r => ω ⟨r.1 + 1, by omega⟩) 0 = _
      simp
    | succ k =>
      change Fin.cons (α := fun _ => S) (ω ⟨0, by omega⟩) (fun r => ω ⟨r.1 + 1, by omega⟩)
        (Fin.succ ⟨k, by omega⟩) = _
      exact Fin.cons_succ _ _ _

private lemma pathPrefix_split_succ_m7 {S : Type*} {m d : ℕ} (h : m = d + 1)
    (j : S) (ω' : Fin d → S) (k : ℕ) (hk : k + 1 ≤ m) :
    pathPrefix (splitPathEquiv_m7 h (j, ω')) (k + 1) hk =
      Fin.cons j (pathPrefix ω' k (by omega)) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change Fin.cons (α := fun _ => S) j ω' 0 = j
    exact Fin.cons_zero _ _
  | succ r =>
    change Fin.cons (α := fun _ => S) j ω' (Fin.succ ⟨r.1, by omega⟩) = ω' ⟨r.1, by omega⟩
    exact Fin.cons_succ _ _ _

private lemma pathProb_split_m7 {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    (x : State S) (π : Plan S) (j : S) (ω' : Fin (M.N - (t + 1)) → S) :
    M.pathProb t x π (splitPathEquiv_m7 (by omega : M.N - t = M.N - (t + 1) + 1) (j, ω')) =
      M.p x.2.2 j x.2.1 *
        M.pathProb (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω' := by
  have hm : M.N - t = M.N - (t + 1) + 1 := by omega
  unfold pathProb
  rw [← (finCongr hm).symm.prod_comp, Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have hval : ((finCongr hm).symm k.succ : ℕ) = k.1 + 1 := rfl
  have heval : splitPathEquiv_m7 hm (j, ω') ((finCongr hm).symm k.succ) = ω' k := by
    change Fin.cons (α := fun _ => S) j ω' k.succ = ω' k
    simp
  have hpref :
      pathPrefix (splitPathEquiv_m7 hm (j, ω')) ((finCongr hm).symm k.succ)
        ((finCongr hm).symm k.succ).isLt.le =
      Fin.cons j (pathPrefix ω' k k.isLt.le) := by
    simpa [hval] using pathPrefix_split_succ_m7 hm j ω' k (by omega)
  have htraj :
      M.trajectory t x π ((finCongr hm).symm k.succ)
        (pathPrefix (splitPathEquiv_m7 hm (j, ω')) ((finCongr hm).symm k.succ)
          ((finCongr hm).symm k.succ).isLt.le) =
      M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) k
        (pathPrefix ω' k k.isLt.le) := by
    rw [hpref]
    exact trajectory_cons_m7 M t x π j k (pathPrefix ω' k k.isLt.le)
  rw [htraj, heval]

private lemma pathProb_nonneg_m7 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (_ht : t ≤ M.N) {x : State S} (hx : M.InBox x) {π : Plan S}
    (hπ : M.PlanAdmissible t x π) (ω : Fin (M.N - t) → S) :
    0 ≤ M.pathProb t x π ω := by
  unfold pathProb
  apply Finset.prod_nonneg
  intro n _
  exact hM.p_nonneg _ _ _
    (trajectory_inBox_m7 M hM hx hπ n n.isLt.le (pathPrefix ω n n.isLt.le)).2

private lemma sum_pathProb_eq_one_m7 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing) :
    ∀ (d : ℕ) (t : ℕ), M.N - t = d → t ≤ M.N →
      ∀ (x : State S), M.InBox x → ∀ (π : Plan S), M.PlanAdmissible t x π →
        ∑ ω : Fin (M.N - t) → S, M.pathProb t x π ω = 1 := by
  intro d
  induction d with
  | zero =>
    intro t hd _ x _ π _
    letI : Unique (Fin (M.N - t) → S) :=
      ⟨⟨fun n => absurd n.isLt (by omega)⟩, fun ω => funext fun n => absurd n.isLt (by omega)⟩
    rw [Fintype.sum_unique]
    unfold pathProb
    exact Finset.prod_eq_one (fun n _ => absurd n.isLt (by omega))
  | succ d ih =>
    intro t hd ht x hx π hπ
    have hlt : t < M.N := by omega
    have hd' : M.N - (t + 1) = d := by omega
    have hm : M.N - t = M.N - (t + 1) + 1 := by omega
    rw [← (splitPathEquiv_m7 hm).sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ j : S,
        ∑ ω' : Fin (M.N - (t + 1)) → S, M.pathProb t x π (splitPathEquiv_m7 hm (j, ω')) =
          M.p x.2.2 j x.2.1 := by
      intro j
      simp_rw [pathProb_split_m7 M hlt x π j]
      rw [← Finset.mul_sum]
      rw [ih (t + 1) hd' hlt (M.next t x (π 0 Fin.elim0) j)
        (inBox_next_m7 M hM hlt hx (hπ 0 (by omega) Fin.elim0) j)
        (shiftPlan π j) (planAdmissible_shift_m7 M hlt hπ j), mul_one]
    simp_rw [hinner]
    exact hM.p_sum x.2.2 x.2.1 hx.2

private lemma sum_pathProb_mul_exp_pos_m7 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t ≤ M.N) {x : State S} (hx : M.InBox x) {π : Plan S}
    (hπ : M.PlanAdmissible t x π) :
    0 < ∑ ω : Fin (M.N - t) → S,
      M.pathProb t x π ω * Real.exp (-(M.kt t) * M.pathUtility t x π ω) := by
  have hsum1 := sum_pathProb_eq_one_m7 M hM (M.N - t) t rfl ht x hx π hπ
  have hex : ∃ ω : Fin (M.N - t) → S, M.pathProb t x π ω ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ ω : Fin (M.N - t) → S, M.pathProb t x π ω = 0 :=
      Finset.sum_eq_zero (fun ω _ => h ω)
    linarith
  rcases hex with ⟨ω₀, hω₀⟩
  have hω₀_pos : 0 < M.pathProb t x π ω₀ :=
    lt_of_le_of_ne (pathProb_nonneg_m7 M hM ht hx hπ ω₀) (Ne.symm hω₀)
  exact Finset.sum_pos'
    (fun ω _ => mul_nonneg (pathProb_nonneg_m7 M hM ht hx hπ ω) (Real.exp_pos _).le)
    ⟨ω₀, Finset.mem_univ _, mul_pos hω₀_pos (Real.exp_pos _)⟩

private lemma trajectory_shiftU {S : Type*} (M : Model S) (B : ℝ) (t : ℕ) (x : State S)
    (π : Plan S) :
    ∀ (n : ℕ) (ω : Fin n → S),
      ({ M with U := fun s C => M.U s C + B } : Model S).trajectory t x π n ω =
        M.trajectory t x π n ω := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ω
    simp only [trajectory, next, ih (Fin.init ω)]

private lemma planAdmissible_shiftU {S : Type*} (M : Model S) (B : ℝ) (t : ℕ) (x : State S)
    (π : Plan S) :
    ({ M with U := fun s C => M.U s C + B } : Model S).PlanAdmissible t x π ↔
      M.PlanAdmissible t x π := by
  unfold PlanAdmissible
  simp only [trajectory_shiftU]

private lemma pathProb_shiftU {S : Type*} (M : Model S) (B : ℝ) (t : ℕ) (x : State S)
    (π : Plan S) (ω : Fin (M.N - t) → S) :
    ({ M with U := fun s C => M.U s C + B } : Model S).pathProb t x π ω =
      M.pathProb t x π ω := by
  unfold pathProb
  simp only [trajectory_shiftU]

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (M : Model S) (hM : M.Standing) (B : ℝ) (M' : Model S)
    (hM' : M' = { M with U := fun s C => M.U s C + B }) (t : ℕ) (ht : t ≤ M.N) (x : State S)
    (hx : M.InBox x) :
    (∀ π : Plan S, M.PlanAdmissible t x π →
      M.fullPathUtility t x π =
        M'.fullPathUtility t x π - (1 - M.β ^ (M.N - t)) / (1 - M.β) * B) ∧
    ∀ π : Plan S, M.PlanAdmissible t x π →
      ((∀ π' : Plan S, M'.PlanAdmissible t x π' →
          M'.fullPathUtility t x π' ≤ M'.fullPathUtility t x π) ↔
        ∀ π' : Plan S, M.PlanAdmissible t x π' →
          M.fullPathUtility t x π' ≤ M.fullPathUtility t x π) := by
  subst hM'
  set c : ℝ := (1 - M.β ^ (M.N - t)) / (1 - M.β) * B
  have hgeom : ∑ n : Fin (M.N - t), M.β ^ (n : ℕ) = (1 - M.β ^ (M.N - t)) / (1 - M.β) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => M.β ^ n), geom_sum_eq hM.β_lt_one.ne]
    have h1 : 1 - M.β ≠ 0 := by linarith [hM.β_lt_one]
    have h2 : M.β - 1 ≠ 0 := by linarith [hM.β_lt_one]
    field_simp [h1, h2]
    ring
  have hshift : ∀ π : Plan S, M.PlanAdmissible t x π →
      M.fullPathUtility t x π =
        ({ M with U := fun s C => M.U s C + B } : Model S).fullPathUtility t x π - c := by
    intro π hπ
    have hkt_pos : 0 < M.kt t := mul_pos hM.k_pos (pow_pos hM.β_pos t)
    have hkt_ne : M.kt t ≠ 0 := hkt_pos.ne'
    have hpos : 0 < ∑ ω : Fin (M.N - t) → S,
        M.pathProb t x π ω * Real.exp (-(M.kt t) * M.pathUtility t x π ω) :=
      sum_pathProb_mul_exp_pos_m7 M hM ht hx hπ
    have hpu : ∀ ω : Fin (M.N - t) → S,
        ({ M with U := fun s C => M.U s C + B } : Model S).pathUtility t x π ω =
          M.pathUtility t x π ω + c := by
      intro ω
      unfold pathUtility
      simp only [trajectory_shiftU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hgeom]
      dsimp only [c]
      ring
    have hkt_eq : ({ M with U := fun s C => M.U s C + B } : Model S).kt t = M.kt t := rfl
    have hsum :
        ∑ ω : Fin (M.N - t) → S,
          ({ M with U := fun s C => M.U s C + B } : Model S).pathProb t x π ω *
            Real.exp (-({ M with U := fun s C => M.U s C + B } : Model S).kt t *
              ({ M with U := fun s C => M.U s C + B } : Model S).pathUtility t x π ω) =
        Real.exp (-(M.kt t) * c) *
          ∑ ω : Fin (M.N - t) → S,
            M.pathProb t x π ω * Real.exp (-(M.kt t) * M.pathUtility t x π ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [pathProb_shiftU, hkt_eq, hpu ω, mul_add, Real.exp_add]
      ring
    unfold fullPathUtility
    rw [hsum, hkt_eq, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    field_simp [hkt_ne]
    ring
  refine ⟨hshift, ?_⟩
  intro π hπ
  constructor
  · intro hopt π' hπ'
    have h1 := hshift π hπ
    have h2 := hshift π' hπ'
    have hle := hopt π' ((planAdmissible_shiftU M B t x π').mpr hπ')
    linarith
  · intro hopt π' hπ'
    have hπ'_M : M.PlanAdmissible t x π' := (planAdmissible_shiftU M B t x π').mp hπ'
    have h1 := hshift π hπ
    have h2 := hshift π' hπ'_M
    have hle := hopt π' hπ'_M
    linarith
