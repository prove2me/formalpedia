-- Prove2me | solution 1 for BlockTranscript.many_positive_transcripts_with_sublinear_queries
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:30:48.091451+00:00
-- url     : https://prove2.me/submissions/ba23590b-1465-470c-990a-eb55a75054fc

import Definitions.hex_03.hex_b1.Def_B66P0403
open BlockTranscript Filter

private theorem sparse (e : ℝ) (he : 0<e) : ∀ᶠ n : ℕ in atTop, (width n : ℝ) ≤ (n:ℝ)^e := by
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop 2 he).bound (sq_pos_of_pos hp)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have hz : 0 ≤ (n:ℝ)^e := Real.rpow_nonneg (by positivity) _
  simp only [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (sq_nonneg (Real.log (n:ℝ))),abs_of_nonneg hz] at hn
  refine (Nat.floor_le (sq_nonneg (Real.logb 2 n))).trans ?_
  rw [Real.logb,div_pow,div_le_iff₀ (sq_pos_of_pos hp)]; simpa only [mul_comm] using hn

private theorem grows : Tendsto width atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop))

private def liftBlocks {n w : ℕ} (v : Fin (n/w) → Word w) : Word n := fun i =>
  if h : i.val < n/w*w then let t := finProdFinEquiv.symm (⟨i.val,h⟩ : Fin (n/w*w)); v t.1 t.2 else false

private theorem extract_lift {n w : ℕ} (v : Fin (n/w) → Word w) (j : Fin (n/w)) (i : Fin w) :
    liftBlocks v (pos j i) = v j i := by
  have h := (finProdFinEquiv (j,i)).isLt
  simp only [liftBlocks,pos,Fin.val_castLE,dif_pos h,Fin.eta,Equiv.symm_apply_apply]

private theorem counts (n w : ℕ) : (target n w).card=2^w ∧
    (transcripts n w).card=2^(n/w*w) ∧ ∀ (x : Word n) j, transcript (w:=w) x j ∈ target n w := by
  classical
  have inject : Function.Injective (@pad n w) := by intro x y h; exact congrArg Prod.snd h
  let encode : (Fin (n/w) → Word w) → (Fin (n/w) → Query n w) := fun v j => pad (v j)
  have inj : Function.Injective encode := by intro v u h; funext j; exact inject (congrFun h j)
  have img : transcripts n w = Finset.univ.image encode := by
    ext t; simp only [transcripts,Finset.mem_image,Finset.mem_univ,true_and]; constructor
    · rintro ⟨x,rfl⟩; exact ⟨fun j i => x (pos j i),rfl⟩
    · rintro ⟨v,rfl⟩; refine ⟨liftBlocks v,?_⟩; funext j; apply congrArg pad; funext i; exact extract_lift v j i
  refine ⟨?_,?_,?_⟩
  · rw [target,Finset.card_image_of_injective _ inject]; simp [Word]
  · rw [img,Finset.card_image_of_injective _ inj]; simp [Word,pow_mul,Nat.mul_comm]
  · intro x j; exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem solution : (∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in Filter.atTop, (BlockTranscript.width n : ℝ) ≤ (n:ℝ)^e) ∧
    (∀ K : ℕ, ∀ᶠ n : ℕ in Filter.atTop, K*(n/BlockTranscript.width n) ≤ n) ∧
    (∀ᶠ n : ℕ in Filter.atTop, let w := BlockTranscript.width n; 0<w ∧ w≤n ∧ n-w < n/w*w ∧
      (BlockTranscript.target n w).card=2^w ∧ (BlockTranscript.transcripts n w).card=2^(n/w*w) ∧
      ∀ (x : BlockTranscript.Word n) j, BlockTranscript.transcript (w:=w) x j ∈ BlockTranscript.target n w) := by
  refine ⟨sparse,?_,?_⟩
  · intro K; filter_upwards [grows.eventually_ge_atTop K] with n hn
    exact (Nat.mul_le_mul_right _ hn).trans (Nat.mul_div_le n _)
  · filter_upwards [grows.eventually_ge_atTop 1,sparse 1 zero_lt_one] with n h1 h2
    rw [Real.rpow_one] at h2
    have hw : width n ≤ n := by exact_mod_cast h2
    have h := Nat.mod_lt n (show 0<width n from h1)
    have d := Nat.mod_add_div n (width n)
    rw [Nat.mul_comm] at d
    exact ⟨h1,hw,by omega,counts n _⟩
