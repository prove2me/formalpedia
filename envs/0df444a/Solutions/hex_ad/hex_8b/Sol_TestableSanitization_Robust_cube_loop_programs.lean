-- Prove2me | solution 1 for TestableSanitization.Robust.cube_loop_programs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:00:38.567262+00:00
-- url     : https://prove2.me/submissions/e210aa06-9dae-4b0e-8e32-8b805d7fee5a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d2.hex_5e.Thm_TestableSanitization_Robust_cube_evaluation_program
import Theorems.hex_89.hex_3f.Thm_TestableSanitization_Robust_isolation_terminal_program
open MeasureTheory TestableSanitization.Robust
private theorem budget (d : ℕ) (α η ζ r : ℝ) (hd : 1 ≤ d) (hα : 1 < α)
    (hη : 0 < η) (hη' : η < 1/2) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hr : 0 < r) :
    let L := α*r
    let m := mParam (η/3) ζ
    let K := KParam (bParam d L r) m ζ
    let H := Real.log (1/ζ) / η
    let Q := H * Real.log (H/ζ) * (L/sParam d L r)^d
    (m:ℝ) ≤ 601*H ∧ (m:ℝ)*(K+1) ≤ 4000000*Q ∧ 0 ≤ Q := by
  intro L m K H Q
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL : r < L := by unfold L; nlinarith
  have hl := hr.trans hL
  let s := sParam d L r
  have hs : 0 < s := by
    unfold s sParam
    rw [sub_pos,Real.lt_sqrt (by positivity),div_pow,Real.sq_sqrt hd0.le,mul_pow]
    norm_num
    nlinarith
  have hs' : s ≤ L := by
    unfold s sParam
    rw [sub_le_iff_le_add,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,div_pow,Real.sq_sqrt hd0.le,mul_pow]
    simp only [div_eq_mul_inv]
    nlinarith [show 0 ≤ L*(4*r*(Real.sqrt d)⁻¹) by positivity]
  let V := (L/s)^d
  have hv : 1 ≤ V := one_le_pow₀ ((le_div_iff₀ hs).mpr (by linarith))
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show 2 ≤ 1/ζ by rw [le_div_iff₀ hζ]; linarith)
  have hh : 1 ≤ H := by
    unfold H
    rw [le_div_iff₀ hη]
    linarith [Real.log_two_gt_d9]
  have hh0 : 0 < H := by linarith
  have h8 : Real.log (8/ζ) ≤ 4*Real.log (1/ζ) := by
    rw [show (8:ℝ)/ζ = 2^3*(1/ζ) by ring,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num at h2 ⊢
    linarith
  have hm : (m:ℝ) ≤ 601*H := by
    have hpos := Real.log_pos (show 1 < 8/ζ by rw [lt_div_iff₀ hζ];linarith)
    have hceil : (m:ℝ) < 50/(η/3)*Real.log (8/ζ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hu : 50/(η/3)*Real.log (8/ζ) ≤ 600*H := by
      unfold H
      field_simp
      linarith
    linarith
  have hm0 : 0 < m := Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.log_pos (by rw [lt_div_iff₀ hζ]; linarith)))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  let J := Real.log (H/ζ)
  have hj : Real.log 2 ≤ J := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hζ];linarith)
  have hj0 : 1/2 ≤ J := by linarith [Real.log_two_gt_d9]
  have hmj : Real.log (8*m/ζ) ≤ 14*J := by
    have h := Real.log_le_log (by positivity : 0 < 8*m/ζ)
      (show 8*m/ζ ≤ 2^13 * (H/ζ) by rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hζ.le; linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
    norm_num at h
    unfold J at *
    linarith
  have hvj : 1/2 ≤ V*J := hj0.trans (le_mul_of_one_le_left (by linarith) hv)
  have hk : (K:ℝ)+1 ≤ 5380*(V*J) := by
    have hb : 0 < bParam d L r := by change 0 < (1/32:ℝ)*(s/L)^d; positivity
    have hc : (K:ℝ) < 12/bParam d L r*Real.log (8*m/ζ)+1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg (by rw [le_div_iff₀ hζ];linarith)))
    have he : 12 / bParam d L r = 384*V := by
      change 12 / ((1/32:ℝ)*(s/L)^d) = 384*(L/s)^d
      rw [div_pow,div_pow]
      field_simp
      ring
    rw [he] at hc
    linarith [mul_le_mul_of_nonneg_left hmj (show 0 ≤ V by linarith)]
  refine ⟨hm,?_,?_⟩
  · change _ ≤ 4000000*(H*J*V)
    have hp := mul_le_mul hm hk (by positivity) (by positivity)
    linarith [show 0 ≤ H*(V*J) from mul_nonneg hh0.le (by linarith)]
  · change 0 ≤ H*J*V
    exact mul_nonneg (mul_nonneg hh0.le (by linarith)) (by linarith)
private theorem stopped {d : ℕ} {P : Program} {f : Pt d → ℝ} {ω : Streams d} {S : State}
    {i j : ℕ} (hi : (run P d f ω S i).status ≠ Status.running) (hij : i ≤ j) :
    run P d f ω S j = run P d f ω S i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm,run,Function.iterate_add_apply]
  apply Function.iterate_fixed
  change step P d f ω (run P d f ω S i) = run P d f ω S i
  unfold step
  split <;> simp_all

private theorem unique_stop {d : ℕ} {P : Program} {f : Pt d → ℝ} {ω : Streams d} {S : State}
    {i j : ℕ} (hi : (run P d f ω S i).status ≠ Status.running)
    (hj : (run P d f ω S j).status ≠ Status.running) :
    run P d f ω S i = run P d f ω S j := by
  rcases le_total i j with h|h
  · exact (stopped hi h).symm
  · exact stopped hj h

private theorem terminal_bounds {d : ℕ} {P : Program} {f : Pt d → ℝ} {ω : Streams d} {S : State}
    {j : ℕ} (hj : (run P d f ω S j).status ≠ Status.running) (i : ℕ) :
    (run P d f ω S i).samples ≤ (run P d f ω S j).samples ∧
    (run P d f ω S i).queries ≤ (run P d f ω S j).queries ∧
    (run P d f ω S i).work ≤ (run P d f ω S j).work := by
  rcases le_total j i with h|h
  · rw [stopped hj h]
    simp
  have hstep (s : State) : s.samples ≤ (step P d f ω s).samples ∧
      s.queries ≤ (step P d f ω s).queries ∧ s.work ≤ (step P d f ω s).work := by
    unfold step
    cases s.status <;> simp only
    · split <;> simp [State.next]
    all_goals simp
  clear hj
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [show run P d f ω S (j+1) = step P d f ω (run P d f ω S j) from Function.iterate_succ_apply' ..]
    obtain ⟨a,b,c⟩ := hstep (run P d f ω S j)
    exact ⟨ih.1.trans a,ih.2.1.trans b,ih.2.2.trans c⟩

private theorem evaluation_value {d : ℕ} {E : Program} {f : Pt d → ℝ} {mem : ℤ → ℝ}
    {y : Pt d} {v : ℝ} (h : EvalsTo E d f mem y v) : outputFn E d f mem y = v := by
  have hex : ∃ w, EvalsTo E d f mem y w := ⟨v,h⟩
  unfold outputFn
  rw [dif_pos hex]
  obtain ⟨i,hi⟩ := Classical.choose_spec hex
  obtain ⟨j,hj⟩ := h
  have he := unique_stop (hi ▸ (by simp : Status.returned (Classical.choose hex) ≠ Status.running))
    (j := j) (by rw [hj]; simp)
  rw [he,hj] at hi
  exact (Status.returned.inj hi).symm

theorem solution :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (d : ℕ) (α η ζ μ : ℝ), 1 ≤ d → 1 < α → 0 < η → η < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < μ →
        ∃ P E : Program, Admissible P ∧ Admissible E ∧ Deterministic E ∧
          (∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f →
            let L := α*r
            let b := bParam d L r
            let m := mParam (η/3) ζ
            let K := KParam b m ζ
            let s := sParam d L r
            let t := s / (16 * (d:ℝ))
            let M := ⌈(r + μ / (η / 2))/t⌉₊
            let Q := fun y : Pt d => (WithLp.toLp 2 (fun i : Fin d =>
              t * (↑(max (-(M:ℤ)) (min (M:ℤ) ⌊y i / t⌋)) : ℝ)) : Pt d)
            let n := (2*M+1)^d
            let N := ⌈512 * (n:ℝ) / (ζ * ((1 / (4 * (d:ℝ)))^d)^2)⌉₊
            let W := fun x : Fin d → UnitAddCircle =>
              (4:ℝ) • (WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc
                (fun _ : Fin d => (-1/2:ℝ)) x).val : Pt d)
            let g := fun (y : Pt d) (x : Fin d → UnitAddCircle) =>
              (Metric.closedBall (0 : Pt d) 1).indicator (fun w => f (Q y + s • w)) (W x)
            let S := fun ω : Streams d =>
              ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
               (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))
            let avg := fun (h : (Fin d → UnitAddCircle) → ℝ) (ω : Streams d) =>
              (∑ j : Fin N, h (j.val • (S ω).1 + (S ω).2)) / N
            let G := fun i ω => avg (g i) ω / avg (fun x => |g i x|) ω
            ∀ ω : Streams d,
              (Accepts P d f (inputs d α η ζ μ r) ω ↔
                isoStat f L b m K (fun i => ω.1 i.val,
                  fun i j => ω.2.2 (i.val * K + j.val)) ≤ η / 3) ∧
              ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                EvalTotal E d f M ∧
                outputFn E d f M = fun y =>
                  if 3 / 5 < (1 - f y * G y ω) / 2 then -f y else f y) ∧
          CostBounded d α η ζ μ
            (fun _ => C * (Real.log (1 / ζ) / η) + C)
            (fun r => C * ((Real.log (1 / ζ) / η) * Real.log ((Real.log (1 / ζ) / η) / ζ) *
              (α * r / sParam d (α * r) r) ^ d) + C)
            (fun r => C * ((d : ℝ) * ((Real.log (1 / ζ) / η) *
              Real.log ((Real.log (1 / ζ) / η) / ζ) * (α * r / sParam d (α * r) r) ^ d) +
              (d : ℝ) ^ 2 * Real.log (1 + μ / r)) *
              Real.log (2 + d + 1 / η + 1 / ζ) ^ k + C)
            P := by





  refine ⟨5000000000,0,by norm_num,?_⟩
  intro d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨P,hP,hterm⟩ := isolation_terminal_program d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨E,hE,hdet,heval⟩ := cube_evaluation_program d α η ζ μ hd hα hη hη' hζ hζ' hμ
  refine ⟨P,E,hP,hE,hdet,?_,?_⟩
  · intro r hr f hf L b m K s t M Q n N W g S avg G ω
    let stat := isoStat f L b m K (fun i => ω.1 i.val, fun i j => ω.2.2 (i.val*K+j.val))
    let inp := inputs d α η ζ μ r
    let R := run P d f ω (initial d inp)
    obtain ⟨j,hj,_,_,_,hmem⟩ := hterm r hr f hf ω
    change (R j).status = (if stat ≤ η/3 then Status.accepted else Status.rejected) at hj
    have hstop : (R j).status ≠ Status.running := by rw [hj]; split <;> simp
    have hacc (mem : ℤ → ℝ) (ha : AcceptsWith P d f inp ω mem) :
        (R j).status = Status.accepted ∧ (R j).cfg.mem = mem := by
      obtain ⟨i,hi,hmi⟩ := ha
      have hi' : (R i).status ≠ Status.running := by rw [hi];simp
      rw [show R j = R i from unique_stop hstop hi']
      exact ⟨hi,hmi⟩
    constructor
    · constructor
      · rintro ⟨mem,ha⟩
        have hh := (hacc mem ha).1
        rw [hj] at hh
        split at hh
        · assumption
        · contradiction
      · intro hle
        exact ⟨(R j).cfg.mem,j,hj.trans (if_pos hle),rfl⟩
    intro mem ha
    obtain ⟨ha',hmem'⟩ := hacc mem ha
    obtain ⟨hi,hu⟩ := hmem ha'
    subst mem
    have hy (y : Pt d) : EvalsTo E d f (R j).cfg.mem y
        (if 3/5 < (1 - f y * G y ω)/2 then -f y else f y) :=
      heval r hr f hf ω _ hi hu y
    constructor
    · intro y
      refine ⟨_,?_,hy y⟩
      split
      · rcases hf.2 y with h|h <;> simp [h]
      · exact hf.2 y
    · funext y
      exact evaluation_value (hy y)
  · intro r hr f hf ω i
    obtain ⟨j,hj,hs,hq,hw,_⟩ := hterm r hr f hf ω
    have hstop : (run P d f ω (initial d (inputs d α η ζ μ r)) j).status ≠ Status.running := by
      rw [hj]
      split <;> simp
    obtain ⟨hs',hq',hw'⟩ := terminal_bounds hstop i
    obtain ⟨hm,hk,hq0⟩ := budget d α η ζ r hd hα hη hη' hζ hζ' hr
    let H := Real.log (1/ζ) / η
    let Q := H * Real.log (H/ζ) * (α*r / sParam d (α*r) r)^d
    have hH : 0 ≤ H := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hζ];linarith)) hη.le
    have hQ : 0 ≤ Q := hq0
    have hR : 0 ≤ (d:ℝ)^2 * Real.log (1+μ/r) :=
      mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [div_pos hμ hr]))
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (hs'.trans hs)
    have h2 := Nat.cast_le (α := ℝ) |>.mpr (hq'.trans hq)
    have h3 := Nat.cast_le (α := ℝ) |>.mpr (hw'.trans hw)
    push_cast at h1 h2 h3
    refine ⟨h1.trans (hm.trans ?_),h2.trans (hk.trans ?_),h3.trans ?_⟩
    · change 601*H ≤ 5000000000*H+5000000000
      linarith only [hH]
    · change 4000000*Q ≤ 5000000000*Q+5000000000
      linarith only [hQ]
    · simp only [pow_zero,mul_one]
      have h4 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) d)
      have h5 : 0 ≤ (d:ℝ)*Q := mul_nonneg (by positivity) hQ
      unfold Q H at h5
      linarith only [h4,h5,hR]
