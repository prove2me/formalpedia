-- Prove2me | solution 2 for WatsonPseudodeterminism.MASeparation.ma_not_subset_npbpp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:31.444913+00:00
-- url     : https://prove2.me/submissions/bba0e583-ed8a-49f1-91e7-9f476bfda0a2

import Theorems.hex_3a.hex_88.Thm_WatsonPseudodeterminism_MASeparation_ma_upper_bound
import Theorems.hex_dc.hex_c8.Thm_WatsonPseudodeterminism_MASeparation_nbpp_amplification
import Theorems.hex_4b.hex_e8.Thm_WatsonPseudodeterminism_MASeparation_nbpp_lower_bound

open WatsonPseudodeterminism.MASeparation

namespace GlueAux

def comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf b => .leaf b
  | .alice bit p q => .alice (bit ∘ f) (comap f g p) (comap f g q)
  | .bob bit p q => .bob (bit ∘ g) (comap f g p) (comap f g q)

theorem eval_comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (P : Protocol X Y) (x : X') (y : Y') :
    (comap f g P).eval x y = P.eval (f x) (g y) := by
  induction P with
  | leaf b => rfl
  | alice bit p q ihp ihq =>
    simp only [comap, Protocol.eval, Function.comp]
    split_ifs <;> assumption
  | bob bit p q ihp ihq =>
    simp only [comap, Protocol.eval, Function.comp]
    split_ifs <;> assumption

theorem depth_comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (P : Protocol X Y) :
    (comap f g P).depth = P.depth := by
  induction P with
  | leaf b => rfl
  | alice bit p q ihp ihq => simp only [comap, Protocol.depth, ihp, ihq]
  | bob bit p q ihp ihq => simp only [comap, Protocol.depth, ihp, ihq]

theorem acceptance_map {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (D : RandomProtocol X Y)
    (x : X') (y : Y') : acceptance (D.map (comap f g)) x y = acceptance D (f x) (g y) := by
  unfold acceptance
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext P
  simp [eval_comap]

theorem depthBound_map {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (D : RandomProtocol X Y)
    (d : ℕ) (h : DepthBound D d) : DepthBound (D.map (comap f g)) d := by
  intro P hP
  rw [PMF.support_map] at hP
  obtain ⟨Q, hQ, rfl⟩ := hP
  rw [depth_comap]; exact h Q hQ

theorem ma_transfer {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (F : PartialFn X Y) (d : ℕ)
    (h : MAProtocol F d) : MAProtocol (fun x y => F (f x) (g y)) d := by
  obtain ⟨k, D, hk, hdep, h1, h0⟩ := h
  refine ⟨k, fun i => (D i).map (comap f g), hk, fun i => depthBound_map f g _ d (hdep i), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := h1 (f x) (g y) hxy
    exact ⟨i, by rw [acceptance_map]; exact hi⟩
  · intro x y hxy i
    rw [acceptance_map]; exact h0 (f x) (g y) hxy i

theorem nbpp_transfer {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (ε : ℝ) (F : PartialFn X Y)
    (d : ℕ) (h : NBPPProtocolErr ε F d) : NBPPProtocolErr ε (fun x y => F (f x) (g y)) d := by
  obtain ⟨k, D, hk, hdep, hgap, h1, h0⟩ := h
  refine ⟨k, fun i => (D i).map (comap f g), hk, fun i => depthBound_map f g _ d (hdep i),
    ?_, ?_, ?_⟩
  · intro x y hxy i
    simp only [acceptance_map]; exact hgap (f x) (g y) hxy i
  · intro x y hxy
    obtain ⟨i, hi⟩ := h1 (f x) (g y) hxy
    exact ⟨i, by rw [acceptance_map]; exact hi⟩
  · intro x y hxy i
    rw [acceptance_map]; exact h0 (f x) (g y) hxy i

theorem nbpp_mono {X Y : Type} (ε : ℝ) (F : PartialFn X Y) (d d' : ℕ) (hdd : d ≤ d')
    (h : NBPPProtocolErr ε F d) : NBPPProtocolErr ε F d' := by
  obtain ⟨k, D, hk, hdep, hgap, h1, h0⟩ := h
  refine ⟨k, D, hk.trans (Nat.pow_le_pow_right (by norm_num) hdd),
    fun i P hP => (hdep i P hP).trans hdd, hgap, h1, h0⟩

end GlueAux

namespace GlueAux

open Filter Topology

theorem exists_large (A : ℝ) (C n₀ : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ n₀ ≤ j ∧ A * (16 * (j : ℝ)) ^ C ≤ 0.02 * 2 ^ j := by
  have hT := tendsto_pow_const_div_const_pow_of_one_lt C (r := (2 : ℝ)) (by norm_num)
  set A' : ℝ := |A| * 16 ^ C + 1 with hA'
  have hA'pos : 0 < A' := by positivity
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ C / 2 ^ j < 0.02 / A' :=
    hT (Iio_mem_nhds (by positivity))
  obtain ⟨j, hj, hj1, hj2⟩ := (hev.and ((eventually_ge_atTop 1).and (eventually_ge_atTop n₀))).exists
  refine ⟨j, hj1, hj2, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hjC : (j : ℝ) ^ C < 0.02 / A' * 2 ^ j := by
    rwa [div_lt_iff₀ h2] at hj
  have hpos : (0 : ℝ) ≤ (j : ℝ) ^ C := by positivity
  calc A * (16 * (j : ℝ)) ^ C ≤ |A| * 16 ^ C * (j : ℝ) ^ C := by
        rw [mul_pow, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hpos
        exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    _ ≤ A' * (j : ℝ) ^ C := by
        apply mul_le_mul_of_nonneg_right _ hpos; rw [hA']; linarith
    _ ≤ A' * (0.02 / A' * 2 ^ j) := by
        apply mul_le_mul_of_nonneg_left hjC.le hA'pos.le
    _ = 0.02 * 2 ^ j := by field_simp

theorem gadgetLength_pos (n : ℕ) (hn : 2 ≤ n) : 0 < gadgetLength n := by
  unfold gadgetLength
  have := Nat.clog_pos (b := 2) (n := n) (by norm_num) (by omega)
  omega

theorem sepSize_ge (t : ℕ) : t + 1 ≤ separationSize t ∧ 4 ≤ separationSize t := by
  unfold separationSize
  have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  constructor <;> nlinarith

theorem growing_sep : Growing separationFamily := by
  unfold Growing
  apply tendsto_atTop_mono _ tendsto_id
  intro t
  show t ≤ separationSize t * gadgetLength (separationSize t)
  have h1 := (sepSize_ge t).1
  have h2 := gadgetLength_pos (separationSize t) (by have := (sepSize_ge t).2; omega)
  calc t ≤ separationSize t := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ h2

end GlueAux

theorem solution : ∃ F : Family, InMA F ∧ ¬ InNBPP F := by
  refine ⟨separationFamily, ⟨GlueAux.growing_sep, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := ma_upper_bound
    refine ⟨2 * C + 1, fun t => ?_⟩
    set n := separationSize t with hn
    have hn4 : 4 ≤ n := (GlueAux.sepSize_ge t).2
    have adm : Admissible n := ⟨t + 1, by omega, rfl⟩
    obtain ⟨d, hd, hma⟩ := hC n adm
    refine ⟨d, ?_, ?_⟩
    · have hh := GlueAux.gadgetLength_pos n (by omega)
      have hlen : separationFamily.length t = n * gadgetLength n := rfl
      rw [hlen]
      set L := Nat.log 2 (n * gadgetLength n)
      have hc : Nat.clog 2 n ≤ L + 1 := by
        have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
          Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n))
        have h2 : Nat.log 2 n ≤ L := Nat.log_mono_right (Nat.le_mul_of_pos_right _ hh)
        omega
      have h3 : L + 1 ≤ (L + 1) ^ (2 * C + 1) := Nat.le_self_pow (by omega) _
      calc d ≤ C * (Nat.clog 2 n + 1) := hd
        _ ≤ C * (2 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (2 * C + 1) * (L + 1) := by nlinarith
        _ ≤ (2 * C + 1) * (L + 1) ^ (2 * C + 1) := Nat.mul_le_mul_left _ h3
    · exact GlueAux.ma_transfer (blockEquiv n (gadgetLength n)) (blockEquiv n (gadgetLength n))
        (liftedFn n) d hma
  · rintro ⟨_, C, hC⟩
    obtain ⟨C1, hC1⟩ := nbpp_amplification 0.01 (by norm_num)
    obtain ⟨n₀, hn₀⟩ := nbpp_lower_bound
    obtain ⟨j, hj1, hj2, hbound⟩ := GlueAux.exists_large ((C1 : ℝ) * C) C n₀
    have hpj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    set t := 2 ^ j - 1 with ht
    have ht1 : t + 1 = 2 ^ j := by omega
    have hnsz : separationSize t = 2 ^ (2 * j + 2) := by
      unfold separationSize; rw [ht1, ← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]
      ring_nf
    set n := separationSize t with hn
    have adm : Admissible n := ⟨t + 1, by omega, rfl⟩
    obtain ⟨d, hd, hnb⟩ := hC t
    have hfun : (fun x y => separationFamily.fn t ((blockEquiv n (gadgetLength n)).symm x)
        ((blockEquiv n (gadgetLength n)).symm y)) = liftedFn n := by
      funext x y
      show liftedFn n (blockEquiv n (gadgetLength n) ((blockEquiv n (gadgetLength n)).symm x))
        (blockEquiv n (gadgetLength n) ((blockEquiv n (gadgetLength n)).symm y)) = liftedFn n x y
      simp only [Equiv.apply_symm_apply]
    have h1 := GlueAux.nbpp_transfer (blockEquiv n (gadgetLength n)).symm
      (blockEquiv n (gadgetLength n)).symm (1 / 3) (separationFamily.fn t) d hnb
    rw [hfun] at h1
    have h2 := hC1 _ _ (liftedFn n) d h1
    -- bound on the cost
    have hlen : separationFamily.length t = n * gadgetLength n := rfl
    have hclog : Nat.clog 2 n = 2 * j + 2 := by rw [hnsz]; exact Nat.clog_pow 2 _ (by norm_num)
    have hN : n * gadgetLength n ≤ 2 ^ (4 * j + 11) := by
      unfold gadgetLength; rw [hclog, hnsz]
      have := Nat.lt_two_pow_self (n := 2 * j + 2)
      calc 2 ^ (2 * j + 2) * (100 * (2 * j + 2)) ≤ 2 ^ (2 * j + 2) * (2 ^ 7 * 2 ^ (2 * j + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (4 * j + 11) := by rw [← pow_add, ← pow_add]; ring_nf
    have hL : Nat.log 2 (separationFamily.length t) + 1 ≤ 16 * j := by
      rw [hlen]
      have := Nat.log_mono_right (b := 2) hN
      rw [Nat.log_pow (by norm_num)] at this
      omega
    have hdC : d ≤ C * (16 * j) ^ C := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
    have hsqrt : Real.sqrt (n : ℝ) = 2 ^ (j + 1) := by
      rw [hnsz, show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul']
      push_cast
      rw [Real.sqrt_sq (by positivity)]
    apply hn₀ n adm (by rw [hnsz]; have := Nat.lt_two_pow_self (n := 2 * j + 2); omega) (C1 * d) _ h2
    rw [hsqrt]
    have hdC' : ((C1 * d : ℕ) : ℝ) ≤ (C1 : ℝ) * C * (16 * (j : ℝ)) ^ C := by
      have : C1 * d ≤ C1 * (C * (16 * j) ^ C) := Nat.mul_le_mul_left _ hdC
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this
      rw [Nat.cast_mul]; linarith [mul_assoc (C1 : ℝ) C ((16 * (j : ℝ)) ^ C)]
    calc ((C1 * d : ℕ) : ℝ) ≤ (C1 : ℝ) * C * (16 * (j : ℝ)) ^ C := hdC'
      _ ≤ 0.02 * 2 ^ j := hbound
      _ = 0.01 * 2 ^ (j + 1) := by ring
