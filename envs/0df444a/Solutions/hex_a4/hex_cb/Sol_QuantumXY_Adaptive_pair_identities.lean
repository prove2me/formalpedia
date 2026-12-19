-- Prove2me | solution 1 for QuantumXY.Adaptive.pair_identities
-- status  : ACCEPTED   (prove)
-- author  : @alingalatan
-- created : 2026-12-18T19:40:10.624679+00:00
-- url     : https://prove2.me/submissions/afbb9459-aad5-41ca-a9cc-f07528335fa0

import Definitions.hex_37.hex_06.Def_QuantumXYAdaptive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped ComplexConjugate

namespace QuantumXY.Adaptive

lemma menu_bounds (k : Fin 270) :
    0 ≤ (k.val:ℝ)/1000 ∧ (k.val:ℝ)/1000 ≤ 269/1000 := by
  have hh : (k.val:ℝ) ≤ 269 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> [positivity; linarith]

private lemma retention (k : Fin 270) :
    1-lossK k = (1-((k.val:ℝ)/1000)^2)/(1+((k.val:ℝ)/1000)^2) := by
  unfold lossK
  field_simp
  ring

lemma mixRate_bounds (k : Fin 270) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (k.val:ℝ)/1000) :
    0 ≤ mixRate k b ∧ mixRate k b ≤ 1 := by
  obtain ⟨hl,hu⟩ := menu_bounds k
  have hm := pow_le_pow_left₀ hb hb' 2
  have hd : 0 < 1-((k.val:ℝ)/1000)^2 := by nlinarith
  have hn : 0 < 1-b^2 := by linarith
  rw [mixRate, retention, div_mul_eq_mul_div]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn, div_le_iff₀ (by positivity)]
  linarith

lemma mixRate_self (k : Fin 270) : mixRate k ((k.val:ℝ)/1000) = 1 := by
  obtain ⟨hl,hu⟩ := menu_bounds k
  have hd : 0 < 1-((k.val:ℝ)/1000)^2 := by nlinarith
  rw [mixRate, retention, div_mul_cancel₀ _ (by positivity), div_self hd.ne']

lemma mixGain_self (k : Fin 270) (D : ℝ) :
    mixGain k ((k.val:ℝ)/1000) D = boostK k*|D| := by
  rw [mixGain, mixRate_self, one_mul, sub_self, zero_mul, add_zero, boostK]
  congr 1
  field_simp
  ring

lemma choose_bounds (k : Fin 270) (D : ℝ) :
    0 ≤ choose k D ∧ choose k D ≤ (k.val:ℝ)/1000 := by
  have hk := (menu_bounds k).1
  unfold choose
  split_ifs <;> constructor <;> linarith

lemma choose_gain (k : Fin 270) (D : ℝ) :
    mixGain k (choose k D) D = tentGain k D := by
  unfold choose tentGain
  split
  · next h => rw [mixGain_self, max_eq_left h]
  · next h =>
      rw [max_eq_right (le_of_not_ge h)]
      split
      · next h' => rw [max_eq_left h']
      · next h' => rw [max_eq_right (le_of_not_ge h')]

section
private lemma unit_conj {z : ℂ} (hz : ‖z‖ = 1) : conj z*z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma root_sq (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  simp [Complex.sqrt]

variable {z w : ℂ}

private lemma root_unit (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖Complex.sqrt (z*w)‖ = 1 := by
  have he : ‖Complex.sqrt (z*w)‖ ^ 2 = 1 := by
    rw [← norm_pow, root_sq, norm_mul, hz, hw, one_mul]
  nlinarith [norm_nonneg (Complex.sqrt (z*w))]

private lemma root_mul (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    conj (Complex.sqrt (z*w))*(z*w) = Complex.sqrt (z*w) := by
  calc
    _ = conj (Complex.sqrt (z*w))*Complex.sqrt (z*w)*Complex.sqrt (z*w) := by
      rw [mul_assoc, ← sq, root_sq]
    _ = _ := by rw [unit_conj (root_unit hz hw), one_mul]

private lemma cross (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    conj w*Complex.sqrt (z*w) = conj (Complex.sqrt (z*w))*z := by
  calc
    _ = conj w*(conj (Complex.sqrt (z*w))*(z*w)) := by rw [root_mul hz hw]
    _ = conj (Complex.sqrt (z*w))*z*(conj w*w) := by ring
    _ = _ := by rw [unit_conj hw, mul_one]

variable (a b c : ℝ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
include hz hw

lemma block_norm :
    ‖block a b c z w false false‖^2 + ‖block a b c z w false true‖^2 +
    ‖block a b c z w true false‖^2 + ‖block a b c z w true true‖^2 =
    2*(a^2+b^2+c^2) := by
  have h := cross hw hz
  rw [mul_comm w z] at h
  have hp : conj (z*w)*(z*w) = 1 := unit_conj (by rw [norm_mul, hz, hw, one_mul])
  rw [map_mul] at hp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    block, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)^2*(1+conj z*conj w*(z*w)) + (b:ℂ)^2*(conj w*w+conj z*z) +
        2*(c:ℂ)^2*(conj r*r) + b*(c:ℂ)*((conj w*r-conj r*z)+(conj r*w-conj z*r)) := by
          unfold r
          ring
    _ = _ := by
      unfold r
      rw [hp, unit_conj hw, unit_conj hz, unit_conj (root_unit hz hw), cross hz hw, h]
      ring

lemma block_left :
    conj (block a b c z w false false)*block a b c z w true false +
    conj (block a b c z w false true)*block a b c z w true true = (↑(2*a*b) : ℂ)*z := by
  simp only [block, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)*b*z*(1+conj w*w) + (a:ℂ)*c*(conj r*(z*w)-r) := by unfold r; ring
    _ = _ := by unfold r; rw [unit_conj hw, root_mul hz hw]; ring

lemma block_right :
    conj (block a b c z w false false)*block a b c z w false true +
    conj (block a b c z w true false)*block a b c z w true true = (↑(2*a*b) : ℂ)*w := by
  simp only [block, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)*b*w*(1+conj z*z) - (a:ℂ)*c*(conj r*(z*w)-r) := by unfold r; ring
    _ = _ := by unfold r; rw [unit_conj hz, root_mul hz hw]; ring

lemma block_inner :
    -4*(conj (block a b c z w false true)*block a b c z w true false).re =
    4*b^2*(-(conj z*w).re)+4*c^2 := by
  have he : conj (block a b c z w false true)*block a b c z w true false =
      (b:ℂ)^2*(conj w*z)-(c:ℂ)^2 := by
    simp only [block, map_add, map_mul, Complex.conj_ofReal]
    let r := Complex.sqrt (z*w)
    calc
      _ = (b:ℂ)^2*(conj w*z)-(c:ℂ)^2*(conj r*r) + (b:ℂ)*c*(conj r*z-conj w*r) := by
        unfold r
        ring
      _ = _ := by unfold r; rw [unit_conj (root_unit hz hw), cross hz hw]; ring
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring
end

variable (k : Fin 270) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ (k.val:ℝ)/1000)

include hb hu in
private lemma base_sq : base k b ^ 2 = mixRate k b/(4*(1+b^2)) := by
  have hm := (mixRate_bounds k hb hu).1
  exact Real.sq_sqrt (by positivity)

include hb hu in
private lemma anti_sq : anti k b ^ 2 = (1-mixRate k b)/2 := by
  have hm := sub_nonneg.mpr (mixRate_bounds k hb hu).2
  exact Real.sq_sqrt (by positivity)

include hb hu in
private lemma normalize (D : ℝ) :
    2*(lo k b D ^ 2 + hi k b D ^ 2 + anti k b ^ 2) = 1 := by
  rw [lo, hi, mul_pow, mul_pow, base_sq k hb hu, anti_sq k hb hu]
  unfold signed
  split <;> field_simp <;> ring

include hb hu in
private lemma retain (D : ℝ) :
    2*lo k b D*hi k b D = (1-lossK k)/2 := by
  have hm := (menu_bounds k).2
  have hn : 0 < 1-b^2 := by nlinarith
  calc
    _ = 2*base k b ^ 2*(1-b^2) := by
      unfold lo hi signed
      split <;> ring
    _ = _ := by
      rw [base_sq k hb hu, mixRate]
      field_simp
      ring

include hb hu in
private lemma reward (D : ℝ) :
    4*hi k b D ^ 2*D + 4*anti k b ^ 2 = D + mixGain k b D := by
  rw [hi, mul_pow, base_sq k hb hu, anti_sq k hb hu, mixGain]
  unfold signed
  split
  · next h => rw [abs_of_nonneg h]; field_simp; ring
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; field_simp; ring

end QuantumXY.Adaptive

open QuantumXY.Adaptive

theorem solution (k : Fin 270) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    let ψ := pair k z w
    let D := -(conj z*w).re
    ‖ψ false false‖^2 + ‖ψ false true‖^2 + ‖ψ true false‖^2 + ‖ψ true true‖^2 = 1 ∧
    conj (ψ false false)*ψ true false + conj (ψ false true)*ψ true true =
      ((1-lossK k : ℝ) : ℂ)*z/2 ∧
    conj (ψ false false)*ψ false true + conj (ψ true false)*ψ true true =
      ((1-lossK k : ℝ) : ℂ)*w/2 ∧
    -4*(conj (ψ false true)*ψ true false).re = D + tentGain k D := by
  obtain ⟨hl,hh⟩ := choose_bounds k (-(conj z*w).re)
  simp only [pair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [block_norm _ _ _ hz hw, normalize k hl hh]
  · rw [block_left _ _ _ hz hw, retain k hl hh, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · rw [block_right _ _ _ hz hw, retain k hl hh, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · rw [block_inner _ _ _ hz hw, reward k hl hh, choose_gain]
