-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.dualTerminalEnergy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:03:37.274764+00:00
-- url     : https://prove2.me/submissions/9dcc7a5c-d978-4785-86fa-c2f23f4d0e13

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Theorems.hex_f3.hex_32.Thm_V7_Stage4AboveTwoDualPhase_terminal_row
import Theorems.hex_c7.hex_27.Thm_V7_Stage4AboveTwoDualPhase_dualResidual_lower
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_d5.hex_67.Thm_O3_Stage2RouteD_pairing_add_left
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_3c.hex_9e.Thm_V7_Stage4AboveTwoIdentity_triangle_sum
import Theorems.hex_6b.hex_d5.Thm_V7_Stage4AboveTwo_conjugate_pos
import Theorems.hex_b2.hex_cd.Thm_V7_Stage4AboveTwo_uniformConstant_pos
import Theorems.hex_67.hex_d9.Thm_V7_aboveGeometry
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwoDualPhase
private lemma coefficient_u_pos (n : ℕ) (hn : 1 ≤ n) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ i ≤ n, 0 < u i := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro i hi
  by_cases hi0 : i = 0
  · simpa [hi0] using hu0
  by_cases hin : i < n
  · exact (hweights i hin).1
  · have hieq : i = n := by omega
    rw [hieq, hun]
    exact (hweights (n - 1) (by omega)).1
private lemma coefficient_u_mono (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ i < n, u i ≤ u (i + 1) := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro i hi
  exact (hweights i hi).2.1
private lemma pairing_add_left (x y z : Point d) :
    O3.pairing (x + y) z = O3.pairing x z + O3.pairing y z := by
  simp [O3.pairing, Finset.sum_add_distrib, add_mul]
private lemma pairing_sub_left (x y z : Point d) :
    O3.pairing (x - y) z = O3.pairing x z - O3.pairing y z := by
  simp [O3.pairing, Finset.sum_sub_distrib, sub_mul]
private lemma pairing_sub_right (x y z : Point d) :
    O3.pairing x (y - z) = O3.pairing x y - O3.pairing x z := by
  simp [O3.pairing, Finset.sum_sub_distrib, mul_sub]
private lemma pairing_smul_left (r : ℝ) (x y : Point d) :
    O3.pairing (r • x) y = r * O3.pairing x y :=
  O3.Stage2RouteD.pairing_smul_left r x y
private lemma pairing_weightedSum_left (m : ℕ) (a : ScalarSeq)
    (X : VectorSeq d) (y : Point d) :
    O3.pairing (weightedSum m a X) y =
      ∑ i ∈ Finset.range m, a i * O3.pairing (X i) y := by
  induction m with
  | zero => simp [weightedSum, O3.pairing]
  | succ m ih =>
    have hsum : weightedSum (m + 1) a X =
        weightedSum m a X + a m • X m := by
      ext j
      simp [weightedSum, Finset.sum_range_succ]
    rw [hsum, pairing_add_left, ih, pairing_smul_left,
      Finset.sum_range_succ]
private lemma sum_succ_sub {E : Type*} [AddCommGroup E]
    (n : ℕ) (f : ℕ → E) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel
private lemma shifted_pairing_telescope (q : VectorSeq d) (g : Point d)
    (j m : ℕ) :
    (∑ l ∈ Finset.range m,
      O3.pairing g (q (j + l) - q (j + l + 1))) =
      O3.pairing g (q j - q (j + m)) := by
  induction m with
  | zero => simp [O3.pairing]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [pairing_sub_right]
    have hidx : j + (m + 1) = j + m + 1 := by omega
    rw [hidx]
    ring
private lemma dualP_pairing_path (n : ℕ) (hn : 1 ≤ n)
    (u : ScalarSeq) (G q : VectorSeq d) :
    (∑ k ∈ Finset.range n,
      O3.pairing (Stage4AboveTwoIdentity.dualP n u G k)
        (q k - q (k + 1))) =
    (∑ k ∈ Finset.range n,
      (1 / u (n - (k + 1))) *
        O3.pairing (G (k + 1)) (q k - q (k + 1))) -
    ∑ j ∈ Finset.range n,
      (1 / u (n - (j + 1)) - 1 / u (n - j)) *
        O3.pairing (G j) (q j - q n) := by
  let delta : ScalarSeq := fun j ↦
    1 / u (n - (j + 1)) - 1 / u (n - j)
  have hexpand :
      (∑ k ∈ Finset.range n,
        O3.pairing (Stage4AboveTwoIdentity.dualP n u G k)
          (q k - q (k + 1))) =
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          O3.pairing (G (k + 1)) (q k - q (k + 1))) -
      ∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range (k + 1),
          delta j * O3.pairing (G j) (q k - q (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Stage4AboveTwoIdentity.dualP, pairing_sub_left, pairing_smul_left]
    change _ - O3.pairing
      (weightedSum (k + 1) (fun j ↦ delta j) G) (q k - q (k + 1)) = _
    rw [pairing_weightedSum_left]
  rw [hexpand]
  congr 1
  have htri := Stage4AboveTwoIdentity.triangle_sum
    (fun k j ↦ delta j * O3.pairing (G j) (q k - q (k + 1))) (n - 1)
  have hnsize : n - 1 + 1 = n := by omega
  rw [hnsize] at htri
  rw [← htri]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  rw [← Finset.mul_sum]
  have ht := shifted_pairing_telescope q (G j) j (n - j)
  have hend : j + (n - j) = n := by omega
  rw [hend] at ht
  have hsize : n - 1 - j + 1 = n - j := by omega
  rw [hsize, ht]
private lemma function_value_cancel (n : ℕ) (w F : ScalarSeq) :
    w 0 * (F 0 - F n) -
      (∑ k ∈ Finset.range n, (w (k + 1) - w k) * (F n - F k)) -
      (∑ k ∈ Finset.range n, w (k + 1) * (F k - F (k + 1))) = 0 := by
  have hdelta := sum_succ_sub n w
  have hshift :
      (∑ k ∈ Finset.range n, w (k + 1) * F (k + 1)) =
      (∑ k ∈ Finset.range n, w k * F k) - w 0 * F 0 + w n * F n := by
    let f : ℕ → ℝ := fun k ↦ w k * F k
    have h := Finset.sum_range_succ' f n
    have h' := Finset.sum_range_succ f n
    dsimp [f] at h h' ⊢
    linarith
  have hdeltaF :
      (∑ k ∈ Finset.range n, (w (k + 1) - w k) * F k) =
      (∑ k ∈ Finset.range n, w (k + 1) * F k) -
        ∑ k ∈ Finset.range n, w k * F k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hlast :
      (∑ k ∈ Finset.range n, w (k + 1) * (F k - F (k + 1))) =
      (∑ k ∈ Finset.range n, w (k + 1) * F k) -
        ∑ k ∈ Finset.range n, w (k + 1) * F (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hmid :
      (∑ k ∈ Finset.range n, (w (k + 1) - w k) * (F n - F k)) =
      F n * (w n - w 0) -
        ((∑ k ∈ Finset.range n, w (k + 1) * F k) -
          ∑ k ∈ Finset.range n, w k * F k) := by
    rw [← hdelta, ← hdeltaF]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hmid, hlast, hshift]
  ring
private lemma function_block_identity (n : ℕ) (hn : 1 ≤ n)
    (u : ScalarSeq) (alpha : ScalarMatrix)
    (oracle : PairOracle d) (G q Z : VectorSeq d)
    (hG : ∀ k ≤ n, G k = oracle.gradient (q k))
    (hq : ∀ k < n,
      q (k + 1) = q k -
        weightedSum (k + 1) (fun i ↦ alpha (n - i) (n - 1 - k)) Z) :
    (∑ k ∈ Finset.range n,
      O3.pairing (Stage4AboveTwoIdentity.dualP n u G k)
        (weightedSum (k + 1) (fun i ↦ alpha (n - i) (n - 1 - k)) Z)) =
    (1 / u n) * (oracle.value (q 0) - oracle.value (q n)) -
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          FunctionBregman oracle.value oracle.gradient (q n) (q k)) -
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          FunctionBregman oracle.value oracle.gradient (q k) (q (k + 1))) := by
  have hQ : ∀ k < n,
      weightedSum (k + 1) (fun i ↦ alpha (n - i) (n - 1 - k)) Z =
        q k - q (k + 1) := by
    intro k hk
    rw [hq k hk]
    abel
  have hpath := dualP_pairing_path n hn u G q
  have hleft :
      (∑ k ∈ Finset.range n,
        O3.pairing (Stage4AboveTwoIdentity.dualP n u G k)
          (weightedSum (k + 1) (fun i ↦ alpha (n - i) (n - 1 - k)) Z)) =
      ∑ k ∈ Finset.range n,
        O3.pairing (Stage4AboveTwoIdentity.dualP n u G k)
          (q k - q (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hQ k (Finset.mem_range.mp hk)]
  rw [hleft, hpath]
  let w : ScalarSeq := fun k ↦ 1 / u (n - k)
  let F : ScalarSeq := fun k ↦ oracle.value (q k)
  have hcancel := function_value_cancel n w F
  dsimp [w, F] at hcancel
  have hrem1 :
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          (oracle.value (q n) - oracle.value (q k) -
            pairing (oracle.gradient (q k)) (q n - q k))) =
      ∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          (oracle.value (q n) - oracle.value (q k) -
            pairing (G k) (q n - q k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hG k (by have := Finset.mem_range.mp hk; omega)]
  have hrem2 :
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          (oracle.value (q k) - oracle.value (q (k + 1)) -
            pairing (oracle.gradient (q (k + 1))) (q k - q (k + 1)))) =
      ∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          (oracle.value (q k) - oracle.value (q (k + 1)) -
            pairing (G (k + 1)) (q k - q (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hG (k + 1) (by have := Finset.mem_range.mp hk; omega)]
  have hflip :
      (∑ j ∈ Finset.range n,
        (1 / u (n - (j + 1)) - 1 / u (n - j)) *
          O3.pairing (G j) (q j - q n)) =
      -(∑ j ∈ Finset.range n,
        (1 / u (n - (j + 1)) - 1 / u (n - j)) *
          O3.pairing (G j) (q n - q j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pairing_sub_right]
    ring
  have hdec1 :
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          (oracle.value (q n) - oracle.value (q k) -
            pairing (G k) (q n - q k))) =
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          (oracle.value (q n) - oracle.value (q k))) -
      ∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1)) - 1 / u (n - k)) *
          pairing (G k) (q n - q k) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hdec2 :
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          (oracle.value (q k) - oracle.value (q (k + 1)) -
            pairing (G (k + 1)) (q k - q (k + 1)))) =
      (∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          (oracle.value (q k) - oracle.value (q (k + 1)))) -
      ∑ k ∈ Finset.range n,
        (1 / u (n - (k + 1))) *
          pairing (G (k + 1)) (q k - q (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  unfold FunctionBregman
  rw [hrem1, hrem2, hflip, hdec1, hdec2]
  linarith
private lemma aboveHstar_zero (p : ℝ) (hp : 2 < p) (d : ℕ) :
    aboveHstar p (0 : Point d) = 0 := by
  rw [aboveHstar]
  have hq : 0 < conjugateExponent p := Stage4AboveTwo.conjugate_pos hp
  change 1 / O3.conjugateExponent p *
    O3.lpNorm (O3.conjugateExponent p) 0 ^ O3.conjugateExponent p = 0
  rw [O3.lpNorm_zero hq, Real.zero_rpow hq.ne']
  ring
private lemma mirror_block_identity (p : ℝ) (hp : 2 < p) (n : ℕ)
    (b : ScalarMatrix) (G r : VectorSeq d)
    (hr0 : r 0 = -(b n n) • G 0)
    (hr : ∀ k < n,
      r (k + 1) = r k -
        weightedSum (k + 2) (fun i ↦ b (n - i) (n - 1 - k)) G) :
    let Z : VectorSeq d := fun i ↦ aboveMirrorMap p (r i)
    (∑ k ∈ Finset.range (n + 1),
      O3.pairing
        (weightedSum (k + 1) (fun i ↦ b (n - i) (n - k)) G) (Z k)) =
      -(∑ k ∈ Finset.range n,
        FunctionBregman (aboveHstar p) (aboveMirrorMap p) (r k) (r (k + 1))) -
      aboveHstar p (r n) -
      FunctionBregman (aboveHstar p) (aboveMirrorMap p) 0 (r 0) := by
  dsimp
  let Z : VectorSeq d := fun i ↦ aboveMirrorMap p (r i)
  have hrow0 : weightedSum 1 (fun i ↦ b (n - i) (n - 0)) G = -(r 0) := by
    rw [hr0]
    ext j
    simp [weightedSum]
  have hrow : ∀ k, 0 < k → k ≤ n →
      weightedSum (k + 1) (fun i ↦ b (n - i) (n - k)) G =
        r (k - 1) - r k := by
    intro k hk0 hkn
    have hu := hr (k - 1) (by omega)
    have hidx₁ : k - 1 + 1 = k := by omega
    have hidx₂ : k - 1 + 2 = k + 1 := by omega
    have hidx₃ : n - 1 - (k - 1) = n - k := by omega
    rw [hidx₁, hidx₂, hidx₃] at hu
    rw [hu]
    abel
  have hrowsum :
      (∑ k ∈ Finset.range (n + 1),
        O3.pairing
          (weightedSum (k + 1) (fun i ↦ b (n - i) (n - k)) G) (Z k)) =
      -O3.pairing (r 0) (Z 0) +
        ∑ k ∈ Finset.range n,
          O3.pairing (r k - r (k + 1)) (Z (k + 1)) := by
    rw [Finset.sum_range_succ']
    rw [hrow0]
    have hneg : O3.pairing (-(r 0)) (Z 0) =
        -O3.pairing (r 0) (Z 0) := by
      simp [O3.pairing, Finset.sum_neg_distrib]
    rw [hneg]
    have hsums :
        (∑ k ∈ Finset.range n,
          O3.pairing
            (weightedSum (k + 1 + 1) (fun i ↦ b (n - i) (n - (k + 1))) G)
            (Z (k + 1))) =
        ∑ k ∈ Finset.range n,
          O3.pairing (r k - r (k + 1)) (Z (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrow (k + 1) (by omega)
        (by have := Finset.mem_range.mp hk; omega)]
      simp only [Nat.succ_sub_one]
    rw [hsums]
    abel
  rw [hrowsum]
  unfold FunctionBregman
  have htel := sum_succ_sub n (fun k ↦ aboveHstar p (r k))
  have hpair :
      (∑ k ∈ Finset.range n,
        O3.pairing (aboveMirrorMap p (r (k + 1))) (r k - r (k + 1))) =
      ∑ k ∈ Finset.range n,
        O3.pairing (r k - r (k + 1)) (Z (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [O3.pairing_comm]
  dsimp [Z] at hpair ⊢
  rw [← hpair, aboveHstar_zero p hp]
  rw [Finset.sum_sub_distrib]
  have hfun :
      (∑ k ∈ Finset.range n,
        (aboveHstar p (r k) - aboveHstar p (r (k + 1)))) =
      aboveHstar p (r 0) - aboveHstar p (r n) := by
    have hneg := congrArg Neg.neg htel
    rw [← Finset.sum_neg_distrib] at hneg
    simpa only [neg_sub] using hneg
  rw [hfun]
  have hbasepair : pairing (aboveMirrorMap p (r 0)) (-r 0) =
      -O3.pairing (r 0) (aboveMirrorMap p (r 0)) := by
    rw [O3.pairing_comm]
    simp [O3.pairing, Finset.sum_neg_distrib]
  simp only [zero_sub]
  rw [hbasepair]
  ring
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      (data.oracle.value (data.q 0) -
        sInf (Set.range data.oracle.value)) / data.u n +
      aboveErrorSum p n data.u data.dw := by
  rcases hass with
    ⟨hdyn, hconv, hcoord, hbdd, htrace, hlen, hqueried, hr0, hupdates⟩
  rcases hdyn with ⟨hn, hcoeff, hr0Dyn, hupdatesDyn⟩
  have hG : ∀ k ≤ n, data.G k = data.oracle.gradient (data.q k) :=
    fun k hk ↦ (hqueried k hk).2
  have hu_pos := coefficient_u_pos
    n hn data.u data.dw data.alpha data.c data.b hcoeff
  have hu_mono := coefficient_u_mono
    n hn data.u data.dw data.alpha data.c data.b hcoeff
  have hterminal := terminal_row
    n hn data.u data.dw data.alpha data.c data.b hcoeff data.G data.r hr0
      (fun k hk ↦ (hupdates k hk).2.1)
  let Z : VectorSeq d := fun i ↦ aboveMirrorMap p (data.r i)
  let Omega : Point d → ℝ := fun y ↦
    aboveUniformConstant p * lpNorm p y ^ p
  have hres := dualResidual_lower p hp n hn data.u data.dw data.alpha
    data.c data.b hcoeff data.G Z
  have hfunc := function_block_identity n hn data.u data.alpha data.oracle
    data.G data.q Z hG (fun k hk ↦ (hupdates k hk).1)
  have hmirror := mirror_block_identity p hp n data.b data.G data.r hr0
    (fun k hk ↦ (hupdates k hk).2.1)
  have hfirst := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient hconv hcoord
  have hbreg : ∀ x y : Point d,
      0 ≤ FunctionBregman data.oracle.value data.oracle.gradient x y := by
    intro x y
    unfold FunctionBregman
    have h := hfirst y x
    linarith
  have hwpos : ∀ k ≤ n, 0 < 1 / data.u (n - k) := by
    intro k hk
    exact one_div_pos.mpr (hu_pos (n - k) (by omega))
  have hdelta : ∀ k < n,
      0 ≤ 1 / data.u (n - (k + 1)) - 1 / data.u (n - k) := by
    intro k hk
    have hi : n - k - 1 < n := by omega
    have hmono := hu_mono (n - k - 1) hi
    have hidx₁ : n - k - 1 + 1 = n - k := by omega
    rw [hidx₁] at hmono
    have hpos₁ := hu_pos (n - k - 1) (by omega)
    have hinv := one_div_le_one_div_of_le hpos₁ hmono
    have hden : n - (k + 1) = n - k - 1 := by omega
    rw [hden]
    linarith
  let gradBlock : ℝ :=
    ∑ k ∈ Finset.range n,
      ((1 / data.u (n - (k + 1))) / 2) *
        (lpNorm (conjugateExponent p)
          (data.G k - data.G (k + 1))) ^ (2 : ℕ)
  let mirrorNormBlock : ℝ :=
    ∑ k ∈ Finset.range n, Omega (Z k - Z (k + 1))
  let bBlock : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      pairing
        (weightedSum (k + 1)
          (fun i ↦ data.b (n - i) (n - k)) data.G) (Z k)
  let alphaBlock : ℝ :=
    ∑ k ∈ Finset.range n,
      pairing (Stage4AboveTwoIdentity.dualP n data.u data.G k)
        (weightedSum (k + 1)
          (fun i ↦ data.alpha (n - i) (n - 1 - k)) Z)
  have hres_blocks :
      -aboveErrorSum p n data.u data.dw ≤
        gradBlock + mirrorNormBlock + bBlock + alphaBlock := by
    simpa [AboveDualResidual, BelowDualResidual, gradBlock, mirrorNormBlock,
      bBlock, alphaBlock, Omega, Z, Stage4AboveTwoIdentity.dualP] using hres
  have hdelta_sum : 0 ≤
      ∑ k ∈ Finset.range n,
        (1 / data.u (n - (k + 1)) - 1 / data.u (n - k)) *
          FunctionBregman data.oracle.value data.oracle.gradient
            (data.q n) (data.q k) := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (hdelta k (Finset.mem_range.mp hk)) (hbreg _ _)
  have hguard_sum : 0 ≤
      ∑ k ∈ Finset.range n,
        (1 / data.u (n - (k + 1))) *
          (FunctionBregman data.oracle.value data.oracle.gradient
              (data.q k) (data.q (k + 1)) -
            (1 / 2) *
              (lpNorm (conjugateExponent p)
                (data.G k - data.G (k + 1))) ^ (2 : ℕ)) := by
    apply Finset.sum_nonneg
    intro k hk
    have hkn := Finset.mem_range.mp hk
    exact mul_nonneg (le_of_lt (hwpos (k + 1) (by omega)))
      (sub_nonneg.mpr (hupdates k hkn).2.2)
  have hfunction_bound :
      gradBlock + alphaBlock ≤
        (1 / data.u n) *
          (data.oracle.value (data.q 0) - data.oracle.value (data.q n)) := by
    have hf := hfunc
    change alphaBlock = _ at hf
    have hgrad_rewrite : gradBlock =
        ∑ k ∈ Finset.range n,
          (1 / data.u (n - (k + 1))) *
            ((1 / 2) *
              (lpNorm (conjugateExponent p)
                (data.G k - data.G (k + 1))) ^ (2 : ℕ)) := by
      dsimp [gradBlock]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hguard_split : 0 ≤
        (∑ k ∈ Finset.range n,
          (1 / data.u (n - (k + 1))) *
            FunctionBregman data.oracle.value data.oracle.gradient
              (data.q k) (data.q (k + 1))) - gradBlock := by
      rw [hgrad_rewrite, ← Finset.sum_sub_distrib]
      have heq :
          (∑ k ∈ Finset.range n,
            ((1 / data.u (n - (k + 1))) *
                FunctionBregman data.oracle.value data.oracle.gradient
                  (data.q k) (data.q (k + 1)) -
              (1 / data.u (n - (k + 1))) *
                (1 / 2 * (lpNorm (conjugateExponent p)
                  (data.G k - data.G (k + 1))) ^ (2 : ℕ)))) =
          ∑ k ∈ Finset.range n,
            (1 / data.u (n - (k + 1))) *
              (FunctionBregman data.oracle.value data.oracle.gradient
                  (data.q k) (data.q (k + 1)) -
                1 / 2 * (lpNorm (conjugateExponent p)
                  (data.G k - data.G (k + 1))) ^ (2 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [heq]
      exact hguard_sum
    linarith
  have hmirror_gap : 0 ≤
      ∑ k ∈ Finset.range n,
        (FunctionBregman (aboveHstar p) (aboveMirrorMap p)
            (data.r k) (data.r (k + 1)) -
          Omega (Z k - Z (k + 1))) := by
    apply Finset.sum_nonneg
    intro k hk
    have hconj := (V7.aboveGeometry p hp d).2.2.2
      (data.r k) (data.r (k + 1))
    have huni := (V7.aboveGeometry p hp d).2.2.1
      (aboveMirrorMap p (data.r (k + 1)))
      (aboveMirrorMap p (data.r k))
    have hnorm : lpNorm p (Z k - Z (k + 1)) =
        lpNorm p (Z (k + 1) - Z k) := by
      dsimp [Z]
      rw [show aboveMirrorMap p (data.r k) - aboveMirrorMap p (data.r (k + 1)) =
        -(aboveMirrorMap p (data.r (k + 1)) - aboveMirrorMap p (data.r k)) by
          abel]
      change O3.lpNorm p (-_) = O3.lpNorm p _
      rw [O3.lpNorm_neg]
    rw [hconj]
    dsimp [Omega]
    rw [hnorm]
    exact sub_nonneg.mpr (by simpa [aboveUniformConstant] using huni)
  have hmirror0 : 0 ≤
      FunctionBregman (aboveHstar p) (aboveMirrorMap p) 0 (data.r 0) := by
    have hconj := (V7.aboveGeometry p hp d).2.2.2
      (0 : Point d) (data.r 0)
    have huni := (V7.aboveGeometry p hp d).2.2.1
      (aboveMirrorMap p (data.r 0)) (aboveMirrorMap p 0)
    rw [hconj]
    have hnonneg : 0 ≤ aboveUniformConstant p *
        lpNorm p (aboveMirrorMap p (data.r 0) - aboveMirrorMap p 0) ^ p :=
      mul_nonneg (Stage4AboveTwo.uniformConstant_pos hp).le
        (Real.rpow_nonneg (O3.lpNorm_nonneg _ _) _)
    exact le_trans hnonneg (by simpa [aboveUniformConstant] using huni)
  have hmirror_bound :
      mirrorNormBlock + bBlock ≤ -aboveHstar p (data.r n) := by
    have hm := hmirror
    change bBlock =
      -(∑ k ∈ Finset.range n,
        FunctionBregman (aboveHstar p) (aboveMirrorMap p)
          (data.r k) (data.r (k + 1))) -
      aboveHstar p (data.r n) -
      FunctionBregman (aboveHstar p) (aboveMirrorMap p) 0 (data.r 0) at hm
    have hnormdef : mirrorNormBlock =
        ∑ k ∈ Finset.range n, Omega (Z k - Z (k + 1)) := rfl
    have hgap_split : 0 ≤
        (∑ k ∈ Finset.range n,
          FunctionBregman (aboveHstar p) (aboveMirrorMap p)
            (data.r k) (data.r (k + 1))) - mirrorNormBlock := by
      rw [hnormdef, ← Finset.sum_sub_distrib]
      exact hmirror_gap
    linarith
  have hcore : aboveHstar p (data.r n) ≤
      (1 / data.u n) *
        (data.oracle.value (data.q 0) - data.oracle.value (data.q n)) +
      aboveErrorSum p n data.u data.dw := by
    linarith
  have hsinf : sInf (Set.range data.oracle.value) ≤
      data.oracle.value (data.q n) :=
    csInf_le hbdd ⟨data.q n, rfl⟩
  have hscale : 0 ≤ 1 / data.u n :=
    le_of_lt (one_div_pos.mpr (hu_pos n le_rfl))
  have hgapscale := mul_le_mul_of_nonneg_left
    (show data.oracle.value (data.q 0) - data.oracle.value (data.q n) ≤
      data.oracle.value (data.q 0) - sInf (Set.range data.oracle.value) by
        linarith) hscale
  calc
    aboveHstar p (data.oracle.gradient (data.q n)) =
        aboveHstar p (data.r n) := by
      rw [← hG n le_rfl, hterminal]
    _ ≤ (1 / data.u n) *
        (data.oracle.value (data.q 0) - data.oracle.value (data.q n)) +
      aboveErrorSum p n data.u data.dw := hcore
    _ ≤ (data.oracle.value (data.q 0) -
          sInf (Set.range data.oracle.value)) / data.u n +
        aboveErrorSum p n data.u data.dw := by
      have := add_le_add_right hgapscale (aboveErrorSum p n data.u data.dw)
      simpa [div_eq_mul_inv, one_div, mul_comm] using this
end V7.Stage4AboveTwoDualPhase
