-- Prove2me | solution 1 for SparseSDP.TwoSided.theorem_7_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:12:19.055309+00:00
-- url     : https://prove2.me/submissions/4e40db9e-4e0f-44f2-b069-c44655248686
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a7.hex_36.Thm_SparseSDP_TwoSided_eq_280
import Theorems.hex_32.hex_c5.Thm_SparseSDP_TwoSided_lemma_7_4
import Theorems.hex_f7.hex_f8.Thm_SparseSDP_TwoSided_lemma_7_6
import Theorems.hex_c9.hex_5c.Thm_SparseSDP_TwoSided_corollary_7_5
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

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


namespace SparseSDP.TwoSided
lemma sum_map_range {α β : Type} [AddCommMonoid β] (xs : List α) (f : α → β) (d : α) :
    (xs.map f).sum = ∑ t ∈ Finset.range xs.length, f (xs.getD t d) := by
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [List.getD_eq_getElem xs d i.isLt]

lemma sumR_range {d k : ℕ} {β : Type} [AddCommMonoid β]
    (rs : List (Round d k)) (f : ℕ → Round d k → β) (dummy : Round d k) :
    sumR rs f = ∑ t ∈ Finset.range rs.length, f t (rs.getD t dummy) := by
  have he : rs.zipIdx.map (fun p => f p.2 p.1) =
      List.ofFn (fun i : Fin rs.length => f i rs[i]) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_zipIdx]
  rw [sumR,he,List.sum_ofFn,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [List.getD_eq_getElem rs dummy i.isLt]

lemma hof_range {d k : ℕ} (M : Fin k → Mat d) (r : ℝ) (rs : List (Round d k))
    (dummy : Round d k) (t : ℕ) (ht : t ≤ rs.length) :
    Hof M r rs t = ∑ τ ∈ Finset.range t, gain M r (rs.getD τ dummy) := by
  rw [Hof,sum_map_range _ _ dummy]
  simp only [List.length_take, Nat.min_eq_left ht]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hit : i < t := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_take,Nat.min_eq_left ht] using hit),
    List.getElem_take,List.getD_eq_getElem _ _ (hit.trans_le ht)]

lemma mean_regret {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (R r ω : ℝ) (rs : List (Round d k)) (T : ℕ) (hlen : rs.length=T) (hT : 1 ≤ T)
    (hM : ∀ j, (M j).IsHermitian) (hn : ∀ j, ‖M j‖ ≤ ω)
    (hR : 0<R) (hr : 0<r) (hω : 0<ω) :
    R * lamMax (rs.map (gain M r)).sum -
      sumR rs (fun t x => hs (gain M r x) (Xmean M R r (etaX d T r ω) rs t)) ≤
      R * Real.log (4*d) / etaX d T r ω + 3*R*etaX d T r ω*r^2*ω^2*T/2 := by
  let dummy : Round d k := ⟨0,0,0,0,0,0,0⟩
  let G := fun t => gain M r (rs.getD t dummy)
  have hG : ∀ t < T, (G t).IsHermitian := by
    intro t ht
    exact (hM _).smul (IsSelfAdjoint.all _)
  have hGn : ∀ t < T, ‖G t‖ ≤ r*ω := by
    intro t ht
    dsimp only [G,gain]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hn _) hr.le
  have hh := eq_280 G T R r ω hG hGn hT hR hr hω
  apply le_trans _ (hh.1.trans hh.2)
  apply le_of_eq
  congr 1
  · rw [sum_map_range _ _ dummy,hlen]
  · rw [sumR_range _ _ dummy,hlen]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [Xmean,G]
    rw [hof_range M r rs dummy t (by rw [hlen]; exact (Finset.mem_range.mp ht).le)]
end SparseSDP.TwoSided


namespace SparseSDP.TwoSided
lemma hs_sub_r {d : ℕ} (A X Y : Mat d) : hs A (X-Y)=hs A X-hs A Y := by
  simp [hs,Matrix.mul_sub]
lemma hs_smul_r {d : ℕ} (a : ℝ) (A X : Mat d) : hs A (a • X)=a*hs A X := by
  simp [hs,Matrix.mul_smul,Matrix.trace_smul]
lemma sumR_const {d k : ℕ} (rs : List (Round d k)) (f : Round d k → ℝ) :
    sumR rs (fun _ x => f x) = (rs.map f).sum := by
  unfold sumR
  have he : (fun p : Round d k × ℕ => f p.1) = f ∘ Prod.fst := rfl
  rw [he,← List.map_map,List.zipIdx_map_fst]
lemma sumR_sub {d k : ℕ} (rs : List (Round d k))
    (f g : ℕ → Round d k → ℝ) : sumR rs (fun t x => f t x-g t x)=sumR rs f-sumR rs g := by
  unfold sumR
  generalize rs.zipIdx=ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at *
    linarith

lemma lanczos_error {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (R r ω η : ℝ) (rs : List (Round d k)) (T : ℕ) (hlen : rs.length=T) (hT : 1 ≤ T)
    (hM : ∀ j, (M j).IsHermitian) (hn : ∀ j, ‖M j‖ ≤ ω)
    (hR : 0<R) (hr : 0<r) (hω : 0<ω)
    (he : ∀ p ∈ rs.zipIdx, WildeQIT.traceNorm
      ((rhoTil p.1-rhoEx M r η rs p.2 p.1).map (fun x : ℝ => (x : ℂ))) ≤ 1/(T:ℝ)) :
    sumR rs (fun t x => hs (gain M r x) (R • rhoEx M r η rs t x-Xtil R x)) ≤ R*r*ω  := by
  have hh := corollary_7_5 M R r ω η rs T hlen hT hM hn hR hr hω he
  apply le_trans _ hh
  unfold sumR
  exact List.sum_le_sum (fun p hp => le_abs_self _)

lemma matrix_error_decomposition {d k : ℕ} (M : Fin k → Mat d) (R r η : ℝ)
    (rs : List (Round d k)) :
    EX M R r rs =
      (R*lamMax (rs.map (gain M r)).sum-
        sumR rs (fun t x => hs (gain M r x) (Xmean M R r η rs t))) +
      sumR rs (fun t x => hs (gain M r x) (Xmean M R r η rs t-R • rhoEx M r η rs t x)) +
      sumR rs (fun t x => hs (gain M r x) (R • rhoEx M r η rs t x-Xtil R x)) := by
  simp_rw [hs_sub_r]
  rw [sumR_sub,sumR_sub,sumR_const]
  unfold EX
  ring
end SparseSDP.TwoSided


open SparseSDP.TwoSided in
theorem solution : ∃ C₀ : ℝ, ∀ (P : Consts), C₀ ≤ P.CL →
    ∀ {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ)
      (c ω R r δ δX : ℝ) (T : ℕ), Alg7Hyp M acc s c ω R r δ → 1 ≤ T → 0 < δX → δX < 1 →
      tapeLaw {tape | ¬ EX M R r (traj P acc s ω R r T δ tape) ≤
          R * Real.log (4 * d) / etaX d T r ω + 3 * R * etaX d T r ω * r ^ 2 * ω ^ 2 * T / 2 +
            2 * R * r * ω * √(2 * T * Real.log (1 / δX)) + R * r * ω} ≤
        ENNReal.ofReal (δX + δ / 3)  := by
  classical
  obtain ⟨C₀,hL⟩ := lemma_7_4
  refine ⟨C₀,?_⟩
  intro P hP d k instD instK M acc s c ω R r δ δX T hyp hT hδ0 hδ1
  let rs := fun tape => traj P acc s ω R r T δ tape
  let η := etaX d T r ω
  let sampling := fun tape => sumR (rs tape) (fun t x =>
    hs (gain M r x) (Xmean M R r η (rs tape) t-R • rhoEx M r η (rs tape) t x))
  let sampleBound := 2*R*r*ω*√(2*T*Real.log (1/δX))
  let traceGood := fun tape => ∀ p ∈ (rs tape).zipIdx,
    WildeQIT.traceNorm ((rhoTil p.1-rhoEx M r η (rs tape) p.2 p.1).map
      (fun x : ℝ => (x : ℂ))) ≤ 1/(T:ℝ)
  have hl := hL P hP M acc s c ω R r δ T hyp hT
  have hs := lemma_7_6 P M acc s c ω R r δ δX T hyp hT hδ0 hδ1
  have hsub : {tape | ¬ EX M R r (rs tape) ≤
        R*Real.log (4*d)/η+3*R*η*r^2*ω^2*T/2+sampleBound+R*r*ω} ⊆
      {tape | ¬ sampling tape ≤ sampleBound} ∪ {tape | ¬ traceGood tape} := by
    intro tape hf
    by_cases hsg : sampling tape ≤ sampleBound
    · by_cases hlg : traceGood tape
      · exfalso
        apply hf
        have hlen := traj_length P acc s ω R r T δ tape
        have hm := mean_regret M R r ω (rs tape) T hlen hT hyp.symm hyp.norm
          hyp.R_pos hyp.r_pos hyp.ω_pos
        have he := lanczos_error M R r ω η (rs tape) T hlen hT hyp.symm hyp.norm
          hyp.R_pos hyp.r_pos hyp.ω_pos hlg
        rw [matrix_error_decomposition M R r η (rs tape)]
        dsimp only [sampling] at hsg
        change _ ≤ R*Real.log (4*d)/η+3*R*η*r^2*ω^2*T/2 at hm
        linarith
      · exact Or.inr hlg
    · exact Or.inl hsg
  calc
    _ ≤ tapeLaw ({tape | ¬ sampling tape ≤ sampleBound} ∪ {tape | ¬ traceGood tape}) :=
      measure_mono hsub
    _ ≤ tapeLaw {tape | ¬ sampling tape ≤ sampleBound} + tapeLaw {tape | ¬ traceGood tape} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal δX+ENNReal.ofReal (δ/3) := add_le_add hs hl
    _ = _ := (ENNReal.ofReal_add hδ0.le (div_nonneg hyp.δ_pos.le (by norm_num) : 0 ≤ δ/3)).symm


