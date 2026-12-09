-- Prove2me | solution 1 for DynApproxIdx.Main.scheduled_word_ram_replay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:23:34.549006+00:00
-- url     : https://prove2.me/submissions/38f5f938-a537-47a9-91b7-733d5e7c7af1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
import Theorems.hex_24.hex_8d.Thm_DynApproxIdx_Main_fifo_replay_at_switch
import Theorems.hex_8e.hex_f7.Thm_DynBrooks_complete_fresh_coin_demand
import Theorems.hex_b1.hex_79.Thm_DynApproxIdx_Main_compile_fifo_with_retirement
import Theorems.hex_33.hex_f2.Thm_DynApproxIdx_Main_retirement_sweep_budget
import Theorems.hex_74.hex_fa.Thm_DynApproxIdx_Main_erase_strided_ram_block

open DynApproxIdx.Main DynBrooks

private noncomputable def externalCharge (k : ℕ) (σ : List Op) : ℕ → ℝ
  | 0 => 0
  | i+1 => queryCharge k σ i

private theorem charge_nonneg (k : ℕ) (σ : List Op) (j : ℕ) : 0 ≤ externalCharge k σ j := by
  cases j with
  | zero => rfl
  | succ i =>
    simp only [externalCharge,queryCharge]
    cases he : σ[i]? with
    | none => exact le_rfl
    | some op => cases op with
      | ins a x | del a => exact le_rfl
      | qry κ pat => cases κ <;> dsimp <;> positivity

private theorem work_ge_one {c : ℝ} (hc : 1 < c) (e k s : ℕ) (hk : 1 ≤ k) (hs : 2^k ≤ s) :
    1 ≤ scaleWork c e k s := by
  have hp : (2:ℝ)^k ≤ s := by exact_mod_cast hs
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  have hkl : (k : ℝ) ≤ Real.logb 2 s := by simpa [Real.logb_pow] using hlog
  have hL : 1 ≤ Real.logb 2 s := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl
  unfold scaleWork
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hL)
  apply (le_div_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mpr
  rw [one_mul]
  calc
    (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ Real.logb 2 s ^ k := pow_le_pow_left₀ (by positivity) hkl k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem time_from_bounds {R : Program} {w j : ℕ} {η : ℕ → BitVec w}
    {inp : List ℕ} {ops : List (List ℕ)} {T S : ℝ} (h : WithinBounds R η inp ops j T S) :
    LeReal (opTime R η inp ops j) T := by
  obtain ⟨st,hs,ht,_⟩ := h
  simpa only [opTime,hs] using ht

private theorem job_budgets {c K : ℝ} {e k s w : ℕ} {R : Program} {τ : List Op}
    {η : ℕ → BitVec w} (h : phaseWithin c e K R k s τ η) :
    ReplayJobBounds R η k s τ (K*s) (K * scaleWork c e k s) (K * s * scaleWork c e k s) := by
  refine ⟨time_from_bounds (h 0 (Nat.zero_le _)),?_,?_⟩
  · intro i o hget hkeep
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hget
    have H := time_from_bounds (h (i+1) (by omega))
    have hz : queryCharge k τ i = 0 := by
      cases o <;> simp_all [queryCharge,keepsOp]
    simpa only [hz,add_zero,scaleWork,mul_assoc] using H
  · intro i hi st hs a ha
    obtain ⟨st',hs',_,hmem⟩ := h i hi
    have he : st' = st := Option.some.inj (hs'.symm.trans hs)
    subst st'
    simpa only [scaleWork,mul_assoc] using hmem a ha

private theorem query_budget {c K : ℝ} {e k s w j i l : ℕ} {R : Program} {σ τ : List Op}
    {η : ℕ → BitVec w} {κ : QKind} {pat : List ℕ} (h : phaseWithin c e K R k s τ η)
    (hj : j = i+1) (hget : σ[i]? = some (.qry κ pat)) (hl : τ[l]? = some (.qry κ pat))
    (htext : textAt τ l = textAt σ i) (hlast : l+1 = τ.length) :
    LeReal (opTime R η [k,s] (τ.map Op.words) τ.length)
      (K * scaleWork c e k s + K * (externalCharge k σ j * Real.logb 2 s ^ e)) := by
  have hQ : queryCharge k τ l = externalCharge k σ j := by
    simp only [hj,externalCharge,queryCharge,hget,hl,htext]
  have H := time_from_bounds (h (l+1) hlast.le)
  rw [← hlast]
  convert H using 1
  dsimp [scaleWork]
  rw [hQ]
  ring

private theorem enlarge {w j : ℕ} {P : Program} {ω : ℕ → BitVec w}
    {inp : List ℕ} {ops : List (List ℕ)} {T S T' S' : ℝ} (hT : T ≤ T') (hS : S ≤ S')
    (h : WithinBounds P ω inp ops j T S) : WithinBounds P ω inp ops j T' S' := by
  obtain ⟨st,hs,⟨m,hm,ht⟩,hmem⟩ := h
  refine ⟨st,hs,⟨m,hm,ht.trans hT⟩,?_⟩
  intro a ha
  obtain ⟨u,hu,hbound⟩ := hmem a ha
  exact ⟨u,hu,hbound.trans hS⟩

private theorem absorb_extra {C L K G A B J : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : J ≤ G*(A+B)) :
    C * L * (A+K*B+J) ≤ (C*(1+K+G))*L*(A+B) := by
  have inside : A+K*B+J ≤ (1+K+G)*(A+B) := by nlinarith only [mul_nonneg hK hA,hB,hJ]
  calc
    _ ≤ C*L*((1+K+G)*(A+B)) := mul_le_mul_of_nonneg_left inside (mul_nonneg hC hL)
    _ = _ := by ring

theorem solution (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (hservice : ∀ s initial, 2 ≤ s → initial ≤ 2*s → ∀ edits : ℕ → Bool,
      replayBacklog (phaseLength s) cap initial edits (phaseLength s) = 0) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (P : DynBrooks.Program) (D : ℝ) (cw : ℕ), 0 ≤ D ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j : ℕ, j ≤ σ.length →
      ∃ (X Y : ScheduledCopy k σ d w (j-1)) (f : DynBrooks.CoinRoute w),
        (∀ ω, Function.Injective (DynBrooks.routeAddr f ω)) ∧
        (∀ (i : ℕ) (κ : QKind) (pat out : List ℕ) (v : ℕ → BitVec w),
          j = i+1 → σ[i]? = some (.qry κ pat) →
          opOutput P (DynBrooks.routedRead f v) [k] (σ.map Op.words) j = some out →
          ∃ l, X.history[l]? = some (.qry κ pat) ∧ textAt X.history l = textAt σ i ∧
            opOutput R (laneWords X.tag v) [k,prefixSize k σ X.start] (X.history.map Op.words)
              (l+1) = some out) ∧
        ∀ v : ℕ → BitVec w, lanesFinish R k d w v →
          Function.Surjective (DynBrooks.routeAddr f (DynBrooks.routedRead f v)) ∧
          (let s := prefixSize k σ X.start
           let t := prefixSize k σ Y.start
           phaseWithin c₀ e₀ K R k s X.history (laneWords X.tag v) →
           phaseWithin c₀ e₀ K R k t Y.history (laneWords Y.tag v) →
           WithinBounds P (DynBrooks.routedRead f v) [k] (σ.map Op.words) j
             (replayTime c₀ e₀ p D k σ j s t) (replaySpace c₀ e₀ p D k σ j s t)) := by
  obtain ⟨p,hcompiler⟩ := compile_fifo_with_retirement c₀ e₀ cap hc₀ erase_strided_ram_block (fifo_replay_at_switch cap hservice)
  refine ⟨p,?_⟩
  intro K d R hK hspace
  obtain ⟨P,C,H,cw,hC,hH,hP⟩ := hcompiler K d R hK hspace
  obtain ⟨E,hE,hbudget⟩ := retirement_sweep_budget c₀ e₀ hc₀ K H hK.le hH
  let G := 1+8*E+E
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨P,C*(1+K+G),max cw (2*d),by positivity,?_⟩
  intro k hk σ hv w hw j hj
  have hww := fun {z : ℕ} (h : z ≤ max cw (2*d)) =>
    (Nat.mul_le_mul_right (widthReq k σ) h).trans hw
  let A := liveScript k σ j
  let B := backgroundScript k σ j
  let s := prefixSize k σ A.start
  let t := prefixSize k σ B.start
  obtain ⟨hA,hB,hquery⟩ := canonical_replay_scripts k σ hv d w j (hww (le_max_right ..)) hj
  obtain ⟨g,hg,hmatch⟩ := hP k hk σ hv w (hww (le_max_left ..)) j hj hA hB
  obtain ⟨f,hinj,hmatches,hsurj⟩ := complete_fresh_coin_demand g hg
  refine ⟨A.scheduled hA,B.scheduled hB,f,hinj,?_,?_⟩
  · intro i κ pat out v hji hop hout
    obtain ⟨l,hl,htext,hlast⟩ := hquery i κ pat hji hop
    refine ⟨l,hl,htext,?_⟩
    rw [hlast]
    exact (hmatch _ v (hmatches v)).1 i κ pat out hji hop hout
  · intro v hfinish
    obtain ⟨hstop,m,hm,hcost⟩ := (hmatch _ v (hmatches v)).2 hfinish
    refine ⟨hsurj _ hstop,?_⟩
    intro _ _ hx hy
    let x := scaleWork c₀ e₀ k s
    let y := scaleWork c₀ e₀ k t
    let q := externalCharge k σ j * Real.logb 2 s ^ e₀
    let M : ℝ := if j=0 then (2:ℝ)^k else 1
    have hxs : 1 ≤ x := work_ge_one hc₀ _ _ _ hk (le_max_right ..)
    have hys : 1 ≤ y := work_ge_one hc₀ _ _ _ hk (le_max_right ..)
    have hlogs (b : ℕ) (hb : 1 ≤ b) : 0 ≤ Real.logb 2 b :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)
    have hq : 0 ≤ q := mul_nonneg (charge_nonneg ..)
      (pow_nonneg (hlogs s (Nat.one_le_two_pow.trans (le_max_right ..))) _)
    let qphase := phaseLength t
    let r := j-1-B.start
    let left := m - sweptSlots m qphase r
    let served := sweptSlots m qphase (r+1) - sweptSlots m qphase r
    have hu : B.start ≤ σ.length := hB.activeFrom.trans (by omega)
    obtain ⟨hmem,hquota,_,hround⟩ := hbudget k hk σ hv B.start hu m hm
    have hleft : (left:ℝ) ≤ E*t*y := (show (left:ℝ) ≤ m by exact_mod_cast Nat.sub_le ..).trans hmem
    have hserved : (served:ℝ) ≤ (1+8*E)*y :=
      (show (served:ℝ) ≤ (sweepQuota m qphase:ℝ) by exact_mod_cast (hround r).2).trans hquota
    have hcost' := hcost (K*x) (K*y) (K*q) (K*s*x) (K*t*y)
      (le_mul_of_one_le_right hK.le hxs) (le_mul_of_one_le_right hK.le hys) (mul_nonneg hK.le hq)
      (job_budgets hx) (job_budgets hy) (by
        intro i κ pat hji hop
        obtain ⟨l,hl,htext,hlast⟩ := hquery i κ pat hji hop
        exact query_budget hx hji hop hl htext hlast)
    have hn : 1 ≤ nAt k σ j := by
      cases j with
      | zero => exact Nat.one_le_two_pow
      | succ i => exact Nat.one_le_two_pow.trans (le_max_right ..)
    have hL : 0 ≤ logN k σ j ^ p := pow_nonneg (hlogs _ hn) _
    have hM : 0 ≤ M := by dsimp [M]; split <;> positivity
    have hx0 := (by linarith : 0 ≤ x)
    have hy0 := (by linarith : 0 ≤ y)
    have hM1 : 1 ≤ M := by
      dsimp [M]; split
      · exact one_le_pow₀ (by norm_num)
      · exact le_rfl
    have htime : y ≤ 1 + (M*(x+y)+q) := by
      have hh := le_mul_of_one_le_left (add_nonneg hx0 hy0) hM1
      linarith
    have hjtime : (served:ℝ) ≤ G*(1+(M*(x+y)+q)) :=
      hserved.trans (mul_le_mul (by dsimp [G]; linarith) htime hy0 hG)
    have hspace' : (t:ℝ)*y ≤ (1+(nAt k σ j:ℝ)) + ((s:ℝ)*x+t*y) := by
      have hh : 0 ≤ (s:ℝ)*x := by positivity
      have hn' : 0 ≤ (nAt k σ j:ℝ) := by positivity
      linarith
    have hjspace : (left:ℝ) ≤ G*((1+(nAt k σ j:ℝ)) + ((s:ℝ)*x+t*y)) :=
      hleft.trans (by
        rw [mul_assoc]
        exact mul_le_mul (by dsimp [G]; linarith) hspace' (by positivity) hG)
    apply enlarge _ _ hcost'
    · change C * _ * (1 + M*(K*x+K*y)+K*q+(served:ℝ)) ≤
        (C*(1+K+G)) * _ * (1 + M*(x+y)+q)
      calc
        _ = C * logN k σ j^p * (1 + K*(M*(x+y)+q)+(served:ℝ)) := by ring
        _ ≤ _ := by
          have HH := absorb_extra hC hL hK.le (by norm_num : (0:ℝ) ≤ 1)
            (show 0 ≤ M*(x+y)+q by positivity) hjtime
          linarith only [HH]
    · change C * _ * (1 + (nAt k σ j:ℝ) + K*s*x + K*t*y + (left:ℝ)) ≤
        (C*(1+K+G)) * _ * (1 + (nAt k σ j:ℝ) + s*x + t*y)
      calc
        _ = C * logN k σ j^p * ((1+(nAt k σ j:ℝ)) + K*((s:ℝ)*x+t*y) + (left:ℝ)) := by ring
        _ ≤ _ := by
          have HH := absorb_extra hC hL hK.le (show 0 ≤ 1+(nAt k σ j:ℝ) by positivity)
            (show 0 ≤ (s:ℝ)*x+t*y by positivity) hjspace
          linarith only [HH]
