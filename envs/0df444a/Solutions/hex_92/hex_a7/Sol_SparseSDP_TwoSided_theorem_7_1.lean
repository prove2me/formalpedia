-- Prove2me | solution 1 for SparseSDP.TwoSided.theorem_7_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:17:48.515827+00:00
-- url     : https://prove2.me/submissions/87e3c3eb-8e97-4f25-a132-3233233530e0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c4.hex_27.Def_SparseSDP_TwoSided_alg7
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
import Theorems.hex_77.hex_c3.Thm_SparseSDP_TwoSided_theorem_7_7
import Theorems.hex_55.hex_47.Thm_SparseSDP_TwoSided_theorem_7_10
import Theorems.hex_80.hex_7b.Thm_SparseSDP_TwoSided_gap_regret_eq
import Theorems.hex_94.hex_ce.Thm_SparseSDP_TwoSided_alg7_cost
import Mathlib
open Matrix MeasureTheory
namespace SparseSDP.TwoSided
lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl
end SparseSDP.TwoSided


open Matrix
namespace SparseSDP.TwoSided
lemma log_lamP_bounds (d k : ℕ) [NeZero d] [NeZero k] (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ lamP k d δ ∧ 0 < Real.log (4*d) ∧ Real.log (4*d) ≤ lamP k d δ ∧
      Real.log (3/δ) ≤ lamP k d δ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (NeZero.one_le : 1 ≤ k)
  have h4 : (1 : ℝ) < 4*d := by nlinarith
  have hden : 16*k*d/δ ≥ 16 := by
    rw [ge_iff_le,le_div_iff₀ hδ]
    nlinarith
  have hl : 1 ≤ Real.log (16 : ℝ) := by
    have hh := Real.log_two_gt_d9
    rw [show (16 : ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num at *
    linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hden
  have hnum : (0 : ℝ) < 16*k*d/δ := by positivity
  refine ⟨hl.trans hlog,Real.log_pos h4,?_,?_⟩
  · apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hδ]
    nlinarith
  · apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith

lemma scalar_matrix_rate (L Λ t q z : ℝ) (hL : 0 < L) (hLL : L ≤ Λ)
    (ht : 1 ≤ t) (hΛ : 1 ≤ Λ) (hq : 0 < q) (hz : 0 ≤ z) (hzΛ : z ≤ Λ)
    (hquad : q^2*(3*t)=2*L) :
    L/q+3*q*t/2+2*√(2*t*z)+1 ≤ 10*√(t*Λ) := by
  have ht0 : 0 ≤ t := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := Real.sq_sqrt (mul_nonneg ht0 hΛ0)
  have hs0 := Real.sqrt_nonneg (t*Λ)
  have hone : 1 ≤ √(t*Λ) := by nlinarith only [ht,hΛ,hs,hs0]
  have he : (3*q*t/2)^2=3*t*L/2 := by
    have hh := congrArg (fun a => a*(3*t/4)) hquad
    nlinarith only [hh]
  have hb : 3*q*t/2 ≤ 2*√(t*Λ) := by
    have hh := mul_le_mul_of_nonneg_left hLL ht0
    nlinarith only [he,hs,hs0,hh,hL,ht]
  have hf : L/q=3*q*t/2 := by
    apply (div_eq_iff hq.ne').mpr
    nlinarith only [hquad]
  have hn := Real.sq_sqrt (show 0 ≤ 2*t*z by positivity)
  have hnb : √(2*t*z) ≤ 2*√(t*Λ) := by
    have hh := mul_le_mul_of_nonneg_left hzΛ ht0
    nlinarith only [hn,hs,hs0,hh,Real.sqrt_nonneg (2*t*z)]
  rw [hf]
  linarith only [hb,hnb,hone,hs0]

lemma matrix_rate_bound (d k T : ℕ) [NeZero d] [NeZero k]
    (R r ω δ : ℝ) (hR : 0 < R) (hr : 0 < r) (hω : 0 < ω) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hT : 1 ≤ T) :
    R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω ≤
      10*(R*r*ω*√(T*lamP k d δ)) := by
  obtain ⟨hΛ,hL,hLL,h3⟩ := log_lamP_bounds d k δ hδ hδ1
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hη : 0 < etaX d T r ω := by unfold etaX; positivity
  have heta : (etaX d T r ω)^2*(r*ω)^2=2*Real.log (4*d)/(3*T) := by
    unfold etaX
    rw [mul_pow,_root_.one_div_pow,Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hη,ne_of_gt hr,ne_of_gt hω]
    <;> ring
  have hquad : (etaX d T r ω*(r*ω))^2*(3*T)=2*Real.log (4*d) := by
    rw [mul_pow,heta]
    field_simp
  have hh := scalar_matrix_rate (Real.log (4*d)) (lamP k d δ) T
    (etaX d T r ω*(r*ω)) (Real.log (3/δ)) hL hLL ht hΛ (by positivity)
    (Real.log_nonneg (by rw [le_div_iff₀ hδ];linarith)) h3 hquad
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ R*r*ω by positivity)
  have he : R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω =
      (R*r*ω)*(Real.log (4*d)/(etaX d T r ω*(r*ω))+3*(etaX d T r ω*(r*ω))*T/2+
        2*√(2*T*Real.log (3/δ))+1) := by
    field_simp [ne_of_gt hη,ne_of_gt hr,ne_of_gt hω]
    <;> ring
  rw [he]
  calc
    _ ≤ (R*r*ω)*(10*√(T*lamP k d δ)) := hh'
    _ = _ := by ring
lemma rounds_accuracy_bound (C a ε Λ CT : ℝ) (hC : 0 < C) (ha : 0 < a)
    (hε : 0 < ε) (hΛ : 0 < Λ) (hCT : C^2 ≤ CT) :
    let T := ⌈CT*(a/ε)^2*Λ⌉₊
    1 ≤ T ∧ C*a*√(Λ/T) ≤ ε := by
  let T := ⌈CT*(a/ε)^2*Λ⌉₊
  have hCT0 : 0 < CT := lt_of_lt_of_le (sq_pos_of_pos hC) hCT
  have hx : 0 < CT*(a/ε)^2*Λ := by positivity
  have htceil : CT*(a/ε)^2*Λ ≤ (T : ℝ) := Nat.le_ceil _
  have hTpos : 0 < (T : ℝ) := hx.trans_le htceil
  have hT1 : 1 ≤ T := by
    have hn : 0 < T := by exact_mod_cast hTpos
    omega
  refine ⟨hT1,?_⟩
  have hh : C^2*(a/ε)^2*Λ ≤ (T : ℝ) := by
    apply le_trans _ htceil
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT (sq_nonneg _)) hΛ.le
  have hh' : C^2*a^2*Λ/ε^2 ≤ (T : ℝ) := by convert hh using 1 <;> ring
  rw [div_le_iff₀ (sq_pos_of_pos hε)] at hh'
  have he : (C*a*√(Λ/T))^2=C^2*a^2*Λ/T := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hb : (C*a*√(Λ/T))^2 ≤ ε^2 := by
    rw [he,div_le_iff₀ hTpos]
    nlinarith only [hh']
  nlinarith only [hb,hε]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
abbrev Alg7State (d k : ℕ) := Vec k × HRep d k × List (Round d k)
noncomputable def alg7Step {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) : Prog (ForInStep (Alg7State d k)) := do
  let mut ell := st.1
  let mut rep := st.2.1
  let mut rounds := st.2.2
  tick 1
  let t := idx + 1
  tick 3
  if rep.dense.isNone ∧ d ≤ s * min (t - 1) k then
    let Hd ← densify acc r rep
    rep := { rep with dense := some Hd }
  -- line 8
  let a ← scale (-ηy) ell
  let p ← softmaxP a
  let J ← sampleCat p
  -- line 10
  let u ← drawSphere d
  -- line 11
  let kt ← op 20 (kRound P d T r ω δ t)
  -- line 12
  let v ← lanczosProg
    (fun w => do
      let h ← applyH acc r rep w
      scale (ηX / 2) h) u kt
  -- line 13
  let nv ← nrm v
  let inv ← op 1 (1 / nv)
  let ψ ← scale inv v
  -- line 14
  let I ← sampleCoord ψ
  -- lines 15–16
  let mut c : Vec k := 0
  for j in List.finRange k do
    tick 1
    let row ← acc.read j I
    let y ← rowDot row ψ
    let z ← op 2 (R * (y / ψ I))
    let cj ← op 3 (clip B z)
    c ← op 1 (Function.update c j cj)
  -- line 17
  ell ← axpy 1 c ell
  rep ← pushGain acc r rep J
  tick 1
  rounds := rounds ++ [⟨p, J, u, kt, ψ, I, c⟩]
  pure (.yield (ell,rep,rounds))

lemma alg7Step_yield {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur cnt : ℕ) :
    ∃ st', ((alg7Step P acc s ω R r T δ ηX B ηy idx st).exec tape cur cnt).1.1 =
      ForInStep.yield st' ∧ st'.2.2.length = st.2.2.length+1 := by
  unfold alg7Step
  dsimp only
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  split <;> (
    simp only [exec_bind,exec_tick,exec_op,exec_pure]
    refine ⟨_, rfl, ?_⟩
    change (st.2.2 ++ [_]).length = _
    simp)

lemma forIn_length {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (size : σ → ℕ) (hstep : ∀ x st tape cur cnt, ∃ st',
      ((step x st).exec tape cur cnt).1.1 = ForInStep.yield st' ∧ size st'=size st+1)
    (st : σ) (tape : Tape) (cur cnt : ℕ) :
    size ((forIn xs st step).exec tape cur cnt).1.1 = size st+xs.length := by
  induction xs generalizing st cur cnt with
  | nil => rw [List.forIn_nil,exec_pure]; simp
  | cons x xs ih =>
    rw [List.forIn_cons,exec_bind]
    obtain ⟨st',hst,hsz⟩ := hstep x st tape cur cnt
    simp only [hst]
    rw [ih,hsz,List.length_cons]
    omega
lemma alg7_rounds_length {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ : ℝ)
    (tape : Tape) (cur cnt : ℕ) :
    (((alg7 P acc s ω R r T δ).exec tape cur cnt).1.1).rounds.length = T := by
  unfold alg7
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  simp only [exec_pure]
  let st0 : Alg7State d k := (0,⟨0,[],none⟩,[])
  have hh := forIn_length (List.range T)
    (alg7Step P acc s ω R r T δ (etaX d T r ω) (clipLevel P k d T R ω δ) (etaY P k d T R ω δ))
    (fun st : Alg7State d k => st.2.2.length)
    (fun x st tape cur cnt => alg7Step_yield P acc s ω R r T δ
      (etaX d T r ω) (clipLevel P k d T R ω δ) (etaY P k d T R ω δ) x st tape cur cnt)
    st0 tape cur (cnt+8+12+12)
  unfold alg7Step at hh
  simpa only [st0,List.length_nil,List.length_range,Nat.zero_add] using hh

lemma traj_length {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ : ℝ) (tape : Tape) :
    (traj P acc s ω R r T δ tape).length=T :=
  alg7_rounds_length P acc s ω R r T δ tape 0 0

end SparseSDP.TwoSided

open Matrix MeasureTheory
namespace SparseSDP.TwoSided
lemma sqrt_average (T : ℝ) (hT : 0 < T) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    √(T*Λ)/T=√(Λ/T) := by
  rw [Real.sqrt_div hΛ,Real.sqrt_mul hT.le]
  have hs : √T*√T=T := Real.mul_self_sqrt hT.le
  field_simp
  nlinarith only [congrArg (fun z => z*√Λ) hs]

lemma two_regrets_gap {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (c ω R r δ : ℝ) (T : ℕ)
    (hyp : Alg7Hyp M acc s c ω R r δ) (hT : 1 ≤ T) (Cy : ℝ) (tape : Tape)
    (hX : EX M R r (traj P acc s ω R r T δ tape) ≤
      R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω)
    (hy : Ey M R r (traj P acc s ω R r T δ tape) ≤ Cy*(R*r*ω*√(T*lamP k d δ))) :
    gap M R r (Xout R (traj P acc s ω R r T δ tape))
      (zout r (traj P acc s ω R r T δ tape)) ≤
      (10+Cy)*(R*r*ω)*√(lamP k d δ/T) := by
  have hlen := traj_length P acc s ω R r T δ tape
  have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [gap_regret_eq M hyp.symm R r _ (by omega),hlen]
  have hb := matrix_rate_bound d k T R r ω δ hyp.R_pos hyp.r_pos hyp.ω_pos hyp.δ_pos hyp.δ_lt hT
  have hΛ := (log_lamP_bounds d k δ hyp.δ_pos hyp.δ_lt).1
  calc
    _ ≤ ((10+Cy)*(R*r*ω)*√(T*lamP k d δ))/T := by
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith only [hX,hy,hb]
    _ = _ := by rw [mul_div_assoc,sqrt_average T ht _ (by linarith)]

lemma game_accuracy : ∃ C₀ : ℝ, ∀ P : Consts, C₀ ≤ P.CL →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {d k : ℕ} [NeZero d] [NeZero k]
      (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r δ : ℝ) (T : ℕ),
      Alg7Hyp M acc s c ω R r δ → 1 ≤ T →
      tapeLaw {tape | ¬ gap M R r (Xout R (traj P acc s ω R r T δ tape))
        (zout r (traj P acc s ω R r T δ tape)) ≤
        C₁*(R*r*ω)*√(lamP k d δ/T)} ≤ ENNReal.ofReal δ := by
  obtain ⟨C₀,hC₀⟩ := theorem_7_7
  refine ⟨C₀,fun P hP => ?_⟩
  obtain ⟨Cy,hCy,hy⟩ := theorem_7_10 P
  refine ⟨10+Cy,by linarith,?_⟩
  intro d k _ _ M acc s c ω R r δ T hyp hT
  have hδ : 0 < δ/3 := by linarith [hyp.δ_pos]
  have hδ1 : δ/3 < 1 := by linarith [hyp.δ_lt]
  have hX := hC₀ P hP M acc s c ω R r δ (δ/3) T hyp hT hδ hδ1
  have hy' := hy M acc s c ω R r δ T hyp hT
  have he : 1/(δ/3)=3/δ := by ring
  rw [he] at hX
  let badX := {tape | ¬ EX M R r (traj P acc s ω R r T δ tape) ≤
      R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω}
  let badY := {tape | ¬ Ey M R r (traj P acc s ω R r T δ tape) ≤ Cy*(R*r*ω*√(T*lamP k d δ))}
  have hinc : {tape | ¬ gap M R r (Xout R (traj P acc s ω R r T δ tape))
        (zout r (traj P acc s ω R r T δ tape)) ≤
        (10+Cy)*(R*r*ω)*√(lamP k d δ/T)} ⊆ badX ∪ badY := by
    intro tape ht
    by_contra hn
    simp only [badX,badY,Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at hn
    exact ht (two_regrets_gap M P acc s c ω R r δ T hyp hT Cy tape hn.1 hn.2)
  calc
    _ ≤ tapeLaw (badX ∪ badY) := measure_mono hinc
    _ ≤ tapeLaw badX+tapeLaw badY := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ/3+δ/3)+ENNReal.ofReal (δ/3) := add_le_add hX hy'
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith [hyp.δ_pos]) (by linarith [hyp.δ_pos])]
      congr 1
      ring
end SparseSDP.TwoSided


open Matrix MeasureTheory
open SparseSDP.TwoSided

/-- **Theorem 7.1** (Main theorem for sampled sparse-oracle SDP solving), pp. 44–45.

Brandão, Dalzell, Gilyén, Vasconcelos, *Solving Sparse SDPs in Sublinear Time*, arXiv:2609.40302,
Theorem 7.1, pp. 44–45.

Three clauses, for `γ = Rrω/ε ≥ 1`, `Λ = log(16kd/δ)`, with `k` constraints in dimension `d`:

1. Eq. (226): for every `T ≥ 1`, except with probability `δ`, `Gap(X^out, z^out) ≤ C₁Rrω√(Λ/T)`.
2. For every round constant `C_T' ≥ C₁²`, at `T = ⌈C_T' γ²Λ⌉`, except with probability `δ`,
   `Gap ≤ ε` ("`T = O(γ²Λ)` rounds suffice"). `C_T'` is quantified after `C₁`, so the clause is
   not vacuous; Algorithm 7 does not read `P.CT`.
3. Eq. (227): the cost at `T = ⌈P.CT γ²Λ⌉` (any `C_T > 0`), on every tape, is `Õ(ds min{γ², k, d/s}γ^{5/2} + (d + ks)γ²)`,
   with `Õ` a constant `C` times `L^κ`, `L = log(2 + d + k + γ + 1/δ)`; `C` depends on the row-read
   constant `c` and on `P`.

`C₁` is chosen after `P` (the `C′` of Eq. (348) depends on the `Θ` constants of Algorithm 7); `C_L`
is sufficiently large. -/
theorem solution : ∃ C₀ : ℝ, ∀ (P : Consts), C₀ ≤ P.CL →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℝ, ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ)
      (ω R r ε δ : ℝ), Alg7Hyp M acc s c ω R r δ → 0 < ε → ε ≤ R * r * ω →
      (∀ T : ℕ, 1 ≤ T →
        tapeLaw {tape | ¬ gap M R r (Xout R (traj P acc s ω R r T δ tape))
            (zout r (traj P acc s ω R r T δ tape)) ≤
          C₁ * (R * r * ω) * √(lamP k d δ / T)} ≤ ENNReal.ofReal δ) ∧
      (∀ CT' : ℝ, C₁ ^ 2 ≤ CT' →
        tapeLaw {tape | ¬ gap M R r
            (Xout R (traj P acc s ω R r ⌈CT' * (R * r * ω / ε) ^ 2 * lamP k d δ⌉₊ δ tape))
            (zout r (traj P acc s ω R r ⌈CT' * (R * r * ω / ε) ^ 2 * lamP k d δ⌉₊ δ tape)) ≤
          ε} ≤ ENNReal.ofReal δ) ∧
      ∀ tape : Tape,
        (runCost (alg7 P acc s ω R r ⌈P.CT * (R * r * ω / ε) ^ 2 * lamP k d δ⌉₊ δ) tape : ℝ) ≤
          C * ((d : ℝ) * s * min ((R * r * ω / ε) ^ 2) (min (k : ℝ) ((d : ℝ) / s)) *
                (R * r * ω / ε) ^ (5 / 2 : ℝ) +
              ((d : ℝ) + k * s) * (R * r * ω / ε) ^ 2) *
            polyL d k (R * r * ω / ε) δ ^ κ  := by
  obtain ⟨C₀,haccuracy⟩ := game_accuracy
  refine ⟨C₀,fun P hP => ?_⟩
  obtain ⟨C₁,hC₁,haccuracy⟩ := haccuracy P hP
  refine ⟨C₁,hC₁,fun c => ?_⟩
  obtain ⟨C,κ,hC,hcost⟩ := alg7_cost P c
  refine ⟨C,κ,hC,?_⟩
  intro d k _ _ M acc s ω R r ε δ hyp hε hεa
  constructor
  · intro T hT
    exact haccuracy M acc s c ω R r δ T hyp hT
  constructor
  · intro CT' hCT'
    have hΛ : 0 < lamP k d δ := lt_of_lt_of_le (by norm_num) (log_lamP_bounds d k δ hyp.δ_pos hyp.δ_lt).1
    have hb := rounds_accuracy_bound C₁ (R*r*ω) ε (lamP k d δ) CT' hC₁
      (mul_pos (mul_pos hyp.R_pos hyp.r_pos) hyp.ω_pos) hε hΛ hCT'
    apply le_trans (measure_mono (fun tape ht => ?_))
      (haccuracy M acc s c ω R r δ _ hyp hb.1)
    intro hg
    exact ht (hg.trans hb.2)
  · exact hcost M acc s ω R r ε δ hyp hε hεa

