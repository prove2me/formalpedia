-- Prove2me | solution 1 for CatalanHashing.Dynamic.three_lane_low_load
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T16:28:32.900451+00:00
-- url     : https://prove2.me/submissions/4e9554e3-86ae-4867-9c88-40c0d4c233dc

import Theorems.hex_6c.hex_63.Thm_CatalanHashing_Dynamic_exact_low_load_answers
import Theorems.hex_99.hex_4b.Thm_CatalanHashing_Dynamic_exact_low_load_span
import Theorems.hex_a3.hex_e4.Thm_CatalanHashing_Dynamic_word_erasure_code
open MeasureTheory
open scoped ENNReal NNReal Classical

namespace CatalanHashing.Dynamic.BackupDepths
open scoped BigOperators

/-- Choose dyadic base densities with a finite total, scaled so that their
spacings satisfy the update budget of the item's size class. -/
theorem exists_depth (δ : ℝ) (hd : 0<δ) :
    ∃ depth : ℕ → ℕ, ∃ C : ℝ, 0<C ∧
      (∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(depth i) ≤ 1/8) ∧
      ∀ s : ℕ, 1 ≤ s → (2:ℝ)^(depth (Nat.log 2 s)) ≤ C*(logC s)^(1+δ) := by
  let p := 1+δ
  let weight (i : ℕ) : ℝ := 1/((i:ℝ)+1)^p
  have summ : Summable weight := by
    apply ((Real.summable_one_div_nat_add_rpow 1 p).mpr (by dsimp [p]; linarith)).congr
    intro i; rw [abs_of_nonneg (by positivity)]
  let Z := 8*(1+∑' i, weight i)
  have nonneg (i : ℕ) : 0 ≤ weight i := by dsimp [weight]; positivity
  have zlarge : 8 ≤ Z := by have h : 0 ≤ ∑' i, weight i := tsum_nonneg nonneg; dsimp only [Z]; linarith
  have zpos : 0<Z := by linarith
  let size (i : ℕ) : ℝ := Z*((i:ℝ)+1)^p
  let depth (i : ℕ) := ⌈Real.logb 2 (size i)⌉₊
  have bounds (i : ℕ) : size i ≤ (2:ℝ)^(depth i) ∧ (2:ℝ)^(depth i) ≤ 2 * size i := by
    have one : 1 ≤ size i := by
      have h := Real.one_le_rpow (show (1:ℝ) ≤ i+1 by linarith [Nat.cast_nonneg (α:=ℝ) i]) (show 0≤p by dsimp [p]; linarith)
      dsimp [size]; nlinarith
    have lg := Real.logb_nonneg (by norm_num : (1:ℝ)<2) one
    constructor
    · have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by linarith : 0<size i)).mp (Nat.le_ceil (Real.logb 2 (size i)))
      simpa [depth] using h
    · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.ceil_lt_add_one lg).le
      rw [Real.rpow_natCast,Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0<size i),Real.rpow_one] at h
      simpa [depth,mul_comm] using h
  refine ⟨depth,2*Z*2^p,by positivity,?_,?_⟩
  · intro I
    calc
      ∑ i ∈ I, (1:ℝ)/2^(depth i) ≤ ∑ i ∈ I, weight i/Z := by
        apply Finset.sum_le_sum; intro i _
        have lt : 0<size i := by dsimp [size]; positivity
        rw [show weight i/Z=1/(size i) by dsimp [weight,size]; rw [div_div, mul_comm Z]]
        exact one_div_le_one_div_of_le lt (bounds i).1
      _ = (∑ i ∈ I,weight i)/Z := by rw [Finset.sum_div]
      _ ≤ 1/8 := by
        have a := summ.sum_le_tsum I (fun i _ => nonneg i)
        apply (div_le_iff₀ zpos).mpr
        dsimp only [Z]; linarith
  · intro s hs
    let i := Nat.log 2 s
    have nn : (0:ℝ)<s := by exact_mod_cast hs
    have sub : (i:ℝ) ≤ Real.logb 2 s := by
      apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) nn).mpr
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : s≠0)
    have ratio : (i:ℝ)+1 ≤ 2*logC s := by
      have a := le_max_left (1:ℝ) (Real.logb 2 s)
      have b := le_max_right (1:ℝ) (Real.logb 2 s)
      unfold logC; linarith
    have grow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ i+1) ratio (by dsimp [p]; linarith : 0≤p)
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (by dsimp [logC]; positivity)] at grow
    calc
      _ ≤ 2*size i := (bounds i).2
      _ ≤ (2*Z)*(2^p*(logC s)^p) := by dsimp [size]; nlinarith [mul_le_mul_of_nonneg_left grow (by positivity : 0 ≤ 2*Z)]
      _ = _ := by ring

end CatalanHashing.Dynamic.BackupDepths

namespace CatalanHashing.Dynamic
open LowLoadTrace BufferAction ThreeLaneBuffer WindowRouting

private theorem make_code (w : ℕ) (hw : 0<w) : ∃ code : Codebook w, GoodCode code := by
  classical
  let enc (s : ℕ) := if h : 2*s ≤ 2^w then (word_erasure_code hw h).choose else fun (_ : Fin s → Word w) (_ : Fin (2*s)) => (0 : Word w)
  let dec (s : ℕ) := if h : 2*s ≤ 2^w then (word_erasure_code hw h).choose_spec.choose else fun (_ : Fin (2*s) → Option (Word w)) => none
  refine ⟨⟨enc,dec⟩,?_⟩
  intro s hs v obs hvals hcount
  simp only [enc,dif_pos hs] at hvals
  exact (show dec s obs=some v from by simpa [dec,hs] using (word_erasure_code hw hs).choose_spec.choose_spec v obs hvals hcount)

end CatalanHashing.Dynamic
open CatalanHashing.Dynamic WindowRouting ThreeLaneBuffer BufferAction LowLoadTrace

theorem solution : 

    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ cw b cg : ℕ,
    ∀ N : ℕ, 1 ≤ N → ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
    ∀ G : ℕ, [NeZero G] → (∃ p : ℕ, G=2^p) → G ≤ N →
    ∀ T : ℕ, 0 < T → 64*T ≤ G →
    ∃ P : Buffer G w b, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ σ : List (Op w), Valid N ε σ →
      (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, nativeAt P T (globalAllowance N cg) σ ω i) ∧
      ∀ e : ℕ, let I := windowIndices T σ e
        64*(∑ i ∈ I, σ[i].rebuildWords) ≤ G →
        ∃ u β : Fin σ.length → Omega w → ℕ,
          (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, nativeCost P T (globalAllowance N cg) σ ω i (u i ω) (β i ω)) ∧
          (∫⁻ ω, ∑ i ∈ I, ((u i ω + β i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
            (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i]) := by
  classical
  intro δ hd
  obtain ⟨base,D,Dpos,density,gap⟩ := BackupDepths.exists_depth δ hd
  obtain ⟨A,estimate⟩ := exact_low_load_span δ hd D Dpos
  refine ⟨2*A,64,1,8,?_⟩
  intro N hN w bits G inst powG fits T hT groups
  obtain ⟨K,rfl⟩ := powG
  have npos : 0 < (N:ℝ) := by exact_mod_cast hN
  have width : N^64 ≤ 2^w := by
    have h : Real.logb 2 ((N:ℝ)^64) ≤ w := by
      rw [Real.logb_pow]; simpa using bits
    have hh := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (pow_pos npos 64)).mp h
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hw : 0<w := by
    by_contra! bad
    have : w=0 := by omega
    rw [this,pow_zero] at width
    have nlarge : 2 ≤ N := by omega
    have too := Nat.pow_le_pow_left nlarge 64
    omega
  obtain ⟨code,hcode⟩ := make_code w hw
  refine ⟨ExactLookup.machineExact code N K base,?_⟩
  intro ε he half σ valid
  have hc := exact_low_load_answers N K T w hT groups fits width base density code hcode ε he half σ valid
  refine ⟨ae_of_all _ (fun ω i => ExactLookup.correctExact code N K T base ω σ (hc ω) i),?_⟩
  intro e
  dsimp only
  intro volume
  let u := ExactLookup.spanExact (G:=2^K) code N K T base σ
  let I := windowIndices T σ e
  refine ⟨u,u,ae_of_all _ (fun ω i hi => ExactLookup.costExact code N K T base ω σ (hc ω) i (Finset.mem_filter.mp hi).1),?_⟩
  have bounds := estimate N K T w hT groups fits width base ⟨density,gap⟩ code hcode ε he half σ valid e volume
  calc
    _ ≤ ∫⁻ ω, 2*∑ i ∈ I, ((u i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w) := by
      apply lintegral_mono; intro ω; dsimp only; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      push_cast
      rw [two_mul]
      calc
        _ ≤ (u i ω : ℝ≥0∞) + u i ω + (1+1) := by gcongr; norm_num
        _ = _ := by ac_rfl
    _ = 2*(∫⁻ ω, ∑ i ∈ I, ((u i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w)) := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 2*((A:ℝ≥0∞)*_) := mul_le_mul_right bounds _
    _ = _ := by push_cast; ring

