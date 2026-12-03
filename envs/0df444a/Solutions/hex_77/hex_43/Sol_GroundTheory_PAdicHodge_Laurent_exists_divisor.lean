-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.exists_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:46.017534+00:00
-- url     : https://prove2.me/submissions/df5d6301-b6bd-42e7-8471-166d4a120a31

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_af.hex_d4.Thm_GroundTheory_PAdicHodge_Laurent_IsUnitOn_inv
import Theorems.hex_70.hex_61.Thm_GroundTheory_PAdicHodge_Laurent_isUnitOn_single_zero_one
import Theorems.hex_4f.hex_c4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_one_of_sub_lt_one
import Theorems.hex_14.hex_4d.Thm_GroundTheory_PAdicHodge_Laurent_unique_dominant_of_perturb
import Theorems.hex_2b.hex_81.Thm_GroundTheory_PAdicHodge_Laurent_low_high_of_unique_dominant
import Theorems.hex_a3.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_divisor_step
import Theorems.hex_b7.hex_20.Thm_GroundTheory_PAdicHodge_Laurent_cmul_sub_right
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_68.hex_4d.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt_of_eventually
import Theorems.hex_96.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_gaussNorm_sub_le
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
import Theorems.hex_97.hex_b1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_assoc
import Theorems.hex_4c.hex_38.Thm_GroundTheory_PAdicHodge_Laurent_cmul_ne_zero
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_54.hex_93.Thm_GroundTheory_PAdicHodge_Laurent_cmul_zero
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_add_le
import Theorems.hex_4b.hex_75.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_cmul
import Theorems.hex_e8.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_zero_iff
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_60.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_comm
import Theorems.hex_f8.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_le
import Theorems.hex_d1.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_zero
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_d9.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ne_zero_of_mem_domSet
import Theorems.hex_52.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_unique_dominant_of_lowIndex_eq_highIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution [IsDiscreteValuationRing (normInteger K)] (hr : 0 < r) {t : ℕ → ℝ}
    (ht0 : t 0 = r) (hmono : Monotone t) (ht1 : ∀ k, t k < 1) (hlim : ∀ ρ < 1, ∃ k, ρ ≤ t k)
    {q' : ℝ} (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) {n₀ : ℕ → ℕ}
    (hn₀ : ∀ k, q' ≤ t (k + 1) ^ n₀ k) (hβ : ∀ k, (t k / t (k + 1)) ^ n₀ k ≤ (1 / 2) ^ (k + 1))
    {d : ℕ → ℤ → K} (hd : ∀ k ρ, 0 < ρ → ConvergesAt (d k) ρ) (hd0 : ∀ k, d k ≠ 0)
    (hv : ∀ k, ∃ v, IsUnitOn v r (t (k + 1)) ∧ Laurent.cmul (d k) v = d (k + 1)) :
    ∃ D : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D ρ) ∧
      ∀ m, ∃ u, IsUnitOn u r (t (m + 1)) ∧ D = Laurent.cmul (d m) u := by
  classical
  choose v hvU hvd using hv
  have hrt : ∀ k, r ≤ t k := fun k => ht0 ▸ hmono (Nat.zero_le k)
  have pos : ∀ ρ, r ≤ ρ → 0 < ρ := fun ρ h => hr.trans_le h
  have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < 1 := fun k =>
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)

  let Spec : ℕ → (ℤ → K) → (ℤ → K) × (ℤ → K) × (ℤ → K) → Prop := fun k D p =>
    (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt p.1 ρ) ∧ (∀ s, r ≤ s → s < 1 → IsUnitOn p.2.1 r s) ∧
      p.1 = Laurent.cmul (d (k + 1)) p.2.1 ∧ IsUnitOn p.2.2 r (t (k + 1)) ∧
      p.1 = Laurent.cmul D p.2.2 ∧
      ∀ ρ ∈ Set.Icc r (t k), gaussNorm (p.2.2 - Pi.single 0 1) ρ ≤ (1 / 2) ^ (k + 1)
  let stepFn : ℕ → (ℤ → K) × (ℤ → K) × (ℤ → K) → (ℤ → K) × (ℤ → K) × (ℤ → K) := fun k p =>
    if h : ∃ p', Spec k p.1 p' then h.choose else p
  obtain ⟨S, S_zero, S_succ⟩ : ∃ S : ℕ → (ℤ → K) × (ℤ → K) × (ℤ → K),
      S 0 = (d 0, Pi.single 0 1, Pi.single 0 1) ∧ ∀ k, S (k + 1) = stepFn k (S k) :=
    ⟨fun k => Nat.rec (d 0, Pi.single 0 1, Pi.single 0 1) stepFn k, rfl, fun k => rfl⟩
  let Inv : ℕ → Prop := fun k => (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (S k).1 ρ) ∧
    IsUnitOn (S k).2.1 r (t (k + 1)) ∧ (S k).1 = Laurent.cmul (d k) (S k).2.1
  have spec_of_inv : ∀ k, Inv k → Spec k (S k).1 (S (k + 1)) := by
    intro k hk
    have hex : ∃ p', Spec k (S k).1 p' := by
      obtain ⟨D', w', z, h1, h2, h3, h4, h5, h6⟩ := divisor_step (δ := (1 / 2) ^ (k + 1)) hr
        (hrt k) (hmono (Nat.le_succ k)) (ht1 _) hq' hbig (hn₀ k) (by positivity)
        (max_lt ((hβ k).trans_lt (hhalf k)) (hhalf k)) (hd k) (hd (k + 1)) (hvU k) (hvd k)
        hk.1 hk.2.1 hk.2.2
      exact ⟨(D', w', z), h1, h2, h3, h4, h5, fun ρ hρ =>
        (h6 ρ hρ).trans (max_le (hβ k) le_rfl)⟩
    rw [S_succ]
    change Spec k (S k).1 (if h : ∃ p', Spec k (S k).1 p' then h.choose else S k)
    rw [dif_pos hex]
    exact hex.choose_spec
  have inv : ∀ k, Inv k := by
    intro k
    induction k with
    | zero =>
      show (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (S 0).1 ρ) ∧ IsUnitOn (S 0).2.1 r (t (0 + 1)) ∧
        (S 0).1 = Laurent.cmul (d 0) (S 0).2.1
      rw [S_zero]
      exact ⟨fun ρ h1 _ => hd 0 ρ (pos ρ h1), isUnitOn_single_zero_one hr (hrt 1),
        (cmul_single_zero_one _).symm⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, -, -, -⟩ := spec_of_inv k ih
      exact ⟨h1, h2 _ (hrt _) (ht1 _), h3⟩
  have spec : ∀ k, Spec k (S k).1 (S (k + 1)) := fun k => spec_of_inv k (inv k)

  obtain ⟨Dk, hDk⟩ : ∃ Dk : ℕ → ℤ → K, ∀ k, Dk k = (S k).1 := ⟨fun k => (S k).1, fun k => rfl⟩
  obtain ⟨zk, hzk⟩ : ∃ zk : ℕ → ℤ → K, ∀ k, zk k = (S (k + 1)).2.2 :=
    ⟨fun k => (S (k + 1)).2.2, fun k => rfl⟩
  have Dconv : ∀ k ρ, r ≤ ρ → ρ < 1 → ConvergesAt (Dk k) ρ := fun k => by
    rw [hDk]; exact (inv k).1
  have Dne : ∀ k, Dk k ≠ 0 := by
    intro k
    rw [hDk, (inv k).2.2]
    exact cmul_ne_zero hr (hd k r hr) ((inv k).2.1.1 r ⟨le_rfl, hrt _⟩) (hd0 k) (inv k).2.1.2.1
  have zconv : ∀ k ρ, r ≤ ρ → ρ ≤ t (k + 1) → ConvergesAt (zk k) ρ := fun k ρ h1 h2 => by
    rw [hzk]; exact (spec k).2.2.2.1.1 ρ ⟨h1, h2⟩
  have zsmall : ∀ k ρ, r ≤ ρ → ρ ≤ t k → gaussNorm (zk k - Pi.single 0 1) ρ ≤ (1 / 2) ^ (k + 1) :=
    fun k ρ h1 h2 => by rw [hzk]; exact (spec k).2.2.2.2.2 ρ ⟨h1, h2⟩
  have zunit : ∀ k, IsUnitOn (zk k) r (t (k + 1)) := fun k => by rw [hzk]; exact (spec k).2.2.2.1
  have zone : ∀ k ρ, r ≤ ρ → ρ ≤ t k → gaussNorm (zk k) ρ = 1 := fun k ρ h1 h2 =>
    gaussNorm_eq_one_of_sub_lt_one (pos ρ h1) (zconv k ρ h1 (h2.trans (hmono (Nat.le_succ k))))
      ((zsmall k ρ h1 h2).trans_lt (hhalf k))
  have Dstep : ∀ k, Dk (k + 1) = Laurent.cmul (Dk k) (zk k) := fun k => by
    rw [hDk, hDk, hzk]; exact (spec k).2.2.2.2.1

  have Ddiff : ∀ k ρ, r ≤ ρ → ρ ≤ t k →
      gaussNorm (Dk (k + 1) - Dk k) ρ ≤ gaussNorm (Dk k) ρ * (1 / 2) ^ (k + 1) := by
    intro k ρ h1 h2
    have h0 := pos ρ h1
    have hρ1 : ρ < 1 := h2.trans_lt (ht1 k)
    have hz := zconv k ρ h1 (h2.trans (hmono (Nat.le_succ k)))
    have e : Dk (k + 1) - Dk k = Laurent.cmul (Dk k) (zk k - Pi.single 0 1) := by
      rw [Dstep, cmul_sub_right h0 (Dconv k ρ h1 hρ1) hz (convergesAt_single 0 1 ρ),
        cmul_single_zero_one]
    rw [e]
    exact (gaussNorm_cmul_le h0 (Dconv k ρ h1 hρ1) (hz.sub h0 (convergesAt_single 0 1 ρ))).trans
      (mul_le_mul_of_nonneg_left (zsmall k ρ h1 h2) (gaussNorm_nonneg h0))
  have Dnorm : ∀ m k, m ≤ k → ∀ ρ, r ≤ ρ → ρ ≤ t m → gaussNorm (Dk k) ρ = gaussNorm (Dk m) ρ := by
    intro m k hmk ρ h1 h2
    induction k, hmk using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      have h0 := pos ρ h1
      have hρk : ρ ≤ t k := h2.trans (hmono hmk)
      have hz := zconv k ρ h1 (hρk.trans (hmono (Nat.le_succ k)))
      have hzne : zk k ≠ 0 := (zunit k).2.1
      rw [Dstep, gaussNorm_cmul h0 (Dconv k ρ h1 (hρk.trans_lt (ht1 k))) hz (Dne k) hzne,
        zone k ρ h1 hρk, mul_one, ih]

  have geom : ∀ G ≥ (0 : ℝ), ∀ e > (0 : ℝ), ∀ m : ℕ, ∃ K₀ ≥ m, ∀ j ≥ K₀, G * (1 / 2) ^ (j + 1) ≤ e := by
    intro G hG e he m
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos he (by linarith : (0:ℝ) < G + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N m, le_max_right _ _, fun j hj => ?_⟩
    have h1 : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (j + 1) ≤ e / (G + 1) := h1.trans hN.le
    calc G * (1 / 2) ^ (j + 1) ≤ (G + 1) * (e / (G + 1)) :=
          mul_le_mul (by linarith) h2 (by positivity) (by linarith)
      _ = e := mul_div_cancel₀ _ (by linarith)
  have Dcauchy : ∀ m ρ, r ≤ ρ → ρ ≤ t m → UCauchy Dk ρ := by
    intro m ρ h1 h2 e he
    obtain ⟨K₀, hK₀m, hK₀⟩ := geom (gaussNorm (Dk m) ρ) (gaussNorm_nonneg (pos ρ h1)) e he m
    refine ⟨K₀, fun j hj n => ?_⟩
    have hρj : ρ ≤ t j := h2.trans (hmono (hK₀m.trans hj))
    have hρ1 : ρ < 1 := h2.trans_lt (ht1 m)
    have hc : ConvergesAt (Dk (j + 1) - Dk j) ρ :=
      (Dconv _ ρ h1 hρ1).sub (pos ρ h1) (Dconv j ρ h1 hρ1)
    refine (hc.le_gaussNorm n).trans ((Ddiff j ρ h1 hρj).trans ?_)
    rw [Dnorm m j (hK₀m.trans hj) ρ h1 h2]
    exact hK₀ j hj

  have Dlimconv : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (limSeq Dk) ρ := fun ρ h1 h2 => by
    obtain ⟨m, hm⟩ := hlim ρ h2
    exact (Dcauchy m ρ h1 hm).convergesAt_of_eventually (pos ρ h1) (K₁ := 0)
      fun k _ => Dconv k ρ h1 h2
  refine ⟨limSeq Dk, Dlimconv, fun m => ?_⟩
  have hJ : ∀ j, t (m + 1) ≤ t (m + j + 1) := fun j => hmono (by omega)
  have hm1 : r ≤ t (m + 1) := hrt _
  have hwm : IsUnitOn (S m).2.1 r (t (m + 1)) := (inv m).2.1
  obtain ⟨U, U_zero, U_succ⟩ : ∃ U : ℕ → ℤ → K, U 0 = Laurent.cmul (S m).2.1 (zk m) ∧
      ∀ j, U (j + 1) = Laurent.cmul (U j) (zk (m + j + 1)) :=
    ⟨fun j => Nat.rec (Laurent.cmul (S m).2.1 (zk m))
      (fun j x => Laurent.cmul x (zk (m + j + 1))) j, rfl, fun j => rfl⟩
  have Uconv : ∀ j ρ, r ≤ ρ → ρ ≤ t (m + 1) → ConvergesAt (U j) ρ := by
    intro j ρ h1 h2
    induction j with
    | zero => rw [U_zero]; exact (hwm.1 ρ ⟨h1, h2⟩).cmul (pos ρ h1) (zconv m ρ h1 h2)
    | succ j ih =>
      rw [U_succ]
      exact ih.cmul (pos ρ h1) (zconv _ ρ h1 (h2.trans (hJ (j + 1))))
  have DU : ∀ j, Dk (m + j + 1) = Laurent.cmul (d m) (U j) := by
    intro j
    induction j with
    | zero =>
      rw [show m + 0 + 1 = m + 1 by omega, Dstep, U_zero, hDk m, (inv m).2.2]
      exact cmul_assoc hr (hd m r hr) (hwm.1 r ⟨le_rfl, hm1⟩) (zconv m r le_rfl hm1)
    | succ j ih =>
      rw [show m + (j + 1) + 1 = (m + j + 1) + 1 by omega, Dstep, ih, U_succ]
      exact cmul_assoc hr (hd m r hr) (Uconv j r le_rfl hm1)
        (zconv _ r le_rfl ((hrt _)))
  have Une : ∀ j, U j ≠ 0 := fun j h0 => Dne (m + j + 1) (by rw [DU j, h0, cmul_zero])
  have Unorm : ∀ j ρ, r ≤ ρ → ρ ≤ t (m + 1) → gaussNorm (U j) ρ = gaussNorm (U 0) ρ := by
    intro j ρ h1 h2
    induction j with
    | zero => rfl
    | succ j ih =>
      have hρ' : ρ ≤ t (m + j + 1) := h2.trans (hJ j)
      rw [U_succ, gaussNorm_cmul (pos ρ h1) (Uconv j ρ h1 h2)
        (zconv _ ρ h1 (hρ'.trans (hmono (Nat.le_succ _)))) (Une j) (zunit _).2.1,
        zone _ ρ h1 hρ', mul_one, ih]
  have Udiff : ∀ j ρ, r ≤ ρ → ρ ≤ t (m + 1) →
      gaussNorm (U (j + 1) - U j) ρ ≤ gaussNorm (U 0) ρ * (1 / 2) ^ (m + j + 1 + 1) := by
    intro j ρ h1 h2
    have h0 := pos ρ h1
    have hρ' : ρ ≤ t (m + j + 1) := h2.trans (hJ j)
    have hz := zconv (m + j + 1) ρ h1 (hρ'.trans (hmono (Nat.le_succ _)))
    have e : U (j + 1) - U j = Laurent.cmul (U j) (zk (m + j + 1) - Pi.single 0 1) := by
      rw [U_succ, cmul_sub_right h0 (Uconv j ρ h1 h2) hz (convergesAt_single 0 1 ρ),
        cmul_single_zero_one]
    rw [e, ← Unorm j ρ h1 h2]
    exact (gaussNorm_cmul_le h0 (Uconv j ρ h1 h2) (hz.sub h0 (convergesAt_single 0 1 ρ))).trans
      (mul_le_mul_of_nonneg_left (zsmall _ ρ h1 hρ') (gaussNorm_nonneg h0))
  have Ucauchy : ∀ ρ, r ≤ ρ → ρ ≤ t (m + 1) → UCauchy U ρ := by
    intro ρ h1 h2 e he
    obtain ⟨K₀, -, hK₀⟩ := geom (gaussNorm (U 0) ρ) (gaussNorm_nonneg (pos ρ h1)) e he 0
    refine ⟨K₀, fun j hj n => ?_⟩
    have hc : ConvergesAt (U (j + 1) - U j) ρ :=
      (Uconv _ ρ h1 h2).sub (pos ρ h1) (Uconv j ρ h1 h2)
    refine (hc.le_gaussNorm n).trans ((Udiff j ρ h1 h2).trans ?_)
    refine le_trans ?_ (hK₀ j hj)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) (gaussNorm_nonneg (pos ρ h1))
  have uconv : ∀ ρ, r ≤ ρ → ρ ≤ t (m + 1) → ConvergesAt (limSeq U) ρ := fun ρ h1 h2 =>
    (Ucauchy ρ h1 h2).convergesAt_of_eventually (pos ρ h1) (K₁ := 0)
      fun j _ => Uconv j ρ h1 h2
  have Ubound : ∀ j ρ, r ≤ ρ → ρ ≤ t (m + 1) →
      gaussNorm (U j - U 0) ρ ≤ gaussNorm (U 0) ρ * (1 / 2) ^ (m + 2) := by
    intro j ρ h1 h2
    have h0 := pos ρ h1
    have hG := gaussNorm_nonneg (a := U 0) h0
    induction j with
    | zero => rw [sub_self, gaussNorm_zero]; positivity
    | succ j ih =>
      rw [show U (j + 1) - U 0 = (U (j + 1) - U j) + (U j - U 0) by ring]
      refine (gaussNorm_add_le h0 ((Uconv _ ρ h1 h2).sub h0 (Uconv j ρ h1 h2))
        ((Uconv j ρ h1 h2).sub h0 (Uconv 0 ρ h1 h2))).trans (max_le ?_ ih)
      refine (Udiff j ρ h1 h2).trans (mul_le_mul_of_nonneg_left ?_ hG)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ubound : ∀ ρ, r ≤ ρ → ρ ≤ t (m + 1) →
      gaussNorm (limSeq U - U 0) ρ ≤ gaussNorm (U 0) ρ * (1 / 2) ^ (m + 2) := by
    intro ρ h1 h2
    refine gaussNorm_le fun n => ?_
    have hlim' : Tendsto (fun j => ‖U j n - U 0 n‖ * ρ ^ n) atTop
        (𝓝 (‖limSeq U n - U 0 n‖ * ρ ^ n)) :=
      ((((Ucauchy ρ h1 h2).tendsto (pos ρ h1) n).sub_const (U 0 n)).norm).mul_const _
    refine le_of_tendsto' hlim' fun j => ?_
    exact (((Uconv j ρ h1 h2).sub (pos ρ h1) (Uconv 0 ρ h1 h2)).le_gaussNorm n).trans
      (Ubound j ρ h1 h2)

  have hU0 : IsUnitOn (U 0) r (t (m + 1)) := by
    rw [U_zero]; exact hwm.cmul hr hm1 (zunit m)
  set N := lowIndex (U 0) r
  have udom : ∀ ρ, r ≤ ρ → ρ ≤ t (m + 1) →
      ‖limSeq U N‖ * ρ ^ N = ‖U 0 N‖ * ρ ^ N ∧
        ∀ m', m' ≠ N → ‖limSeq U m'‖ * ρ ^ m' < ‖limSeq U N‖ * ρ ^ N := by
    intro ρ h1 h2
    have h0 := pos ρ h1
    have hN := unique_dominant_of_lowIndex_eq_highIndex hr hU0.1 hU0.2.1 hU0.2.2 ⟨h1, h2⟩
    have hg : gaussNorm (U 0) ρ = ‖U 0 N‖ * ρ ^ N :=
      le_antisymm (gaussNorm_le fun m' => by
        by_cases hm' : m' = N
        · rw [hm']
        · exact (hN m' hm').le) ((Uconv 0 ρ h1 h2).le_gaussNorm N)
    have hpos : 0 < gaussNorm (U 0) ρ := gaussNorm_pos h0 (Uconv 0 ρ h1 h2) (Une 0)
    have hsmall : gaussNorm (limSeq U - U 0) ρ < ‖U 0 N‖ * ρ ^ N := by
      rw [← hg]
      refine (ubound ρ h1 h2).trans_lt ?_
      have : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      nlinarith
    exact unique_dominant_of_perturb h0 hN ((uconv ρ h1 h2).sub h0 (Uconv 0 ρ h1 h2)) hsmall
  have huN : limSeq U N ≠ 0 := by
    intro h0
    have := (udom r le_rfl hm1).1
    rw [h0, norm_zero, zero_mul] at this
    have hpos := norm_pos_iff.2 (ne_zero_of_mem_domSet hr (Uconv 0 r le_rfl hm1) (Une 0)
      (lowIndex_mem hr (Uconv 0 r le_rfl hm1) (Une 0)))
    have := zpow_pos hr N
    nlinarith
  have hu : IsUnitOn (limSeq U) r (t (m + 1)) := by
    refine ⟨fun ρ hρ => uconv ρ hρ.1 hρ.2, fun h0 => huN (by rw [h0]; rfl), ?_⟩
    have e1 := (low_high_of_unique_dominant hr (uconv r le_rfl hm1) (udom r le_rfl hm1).2 huN).1
    have e2 := (low_high_of_unique_dominant (pos _ hm1) (uconv _ hm1 le_rfl)
      (udom _ hm1 le_rfl).2 huN).2
    rw [e1, e2]
  refine ⟨limSeq U, hu, ?_⟩

  have hcr : ConvergesAt (limSeq Dk - Laurent.cmul (d m) (limSeq U)) r :=
    (Dlimconv r le_rfl (hm1.trans_lt (ht1 _))).sub hr ((hd m r hr).cmul hr (uconv r le_rfl hm1))
  have hbound : ∀ e > (0 : ℝ), gaussNorm (limSeq Dk - Laurent.cmul (d m) (limSeq U)) r ≤ e := by
    intro e he
    have hG : 0 < 1 + gaussNorm (d m) r := by linarith [gaussNorm_nonneg (a := d m) hr]
    obtain ⟨K₁, hK₁⟩ := (Dcauchy 0 r le_rfl (hrt 0)).gaussNorm_sub_le hr he
    obtain ⟨K₂, hK₂⟩ := (Ucauchy r le_rfl hm1).gaussNorm_sub_le hr (div_pos he hG)
    set j := max K₁ K₂
    have e1 : limSeq Dk - Laurent.cmul (d m) (limSeq U) =
        (limSeq Dk - Dk (m + j + 1)) + Laurent.cmul (d m) (U j - limSeq U) := by
      rw [cmul_sub_right hr (hd m r hr) (Uconv j r le_rfl hm1) (uconv r le_rfl hm1), DU j]
      ring
    rw [e1]
    refine (gaussNorm_add_le hr ((Dlimconv r le_rfl (hm1.trans_lt (ht1 _))).sub hr
      (Dconv _ r le_rfl (hm1.trans_lt (ht1 _))))
      ((hd m r hr).cmul hr ((Uconv j r le_rfl hm1).sub hr (uconv r le_rfl hm1)))).trans
      (max_le (hK₁ _ (by omega)) ?_)
    refine (gaussNorm_cmul_le hr (hd m r hr) ((Uconv j r le_rfl hm1).sub hr
      (uconv r le_rfl hm1))).trans ?_
    rw [gaussNorm_sub_comm]
    calc gaussNorm (d m) r * gaussNorm (limSeq U - U j) r
        ≤ (1 + gaussNorm (d m) r) * (e / (1 + gaussNorm (d m) r)) :=
          mul_le_mul (by linarith) (hK₂ j (le_max_right _ _)) (gaussNorm_nonneg hr) hG.le
      _ = e := mul_div_cancel₀ _ hG.ne'
  have h0 : gaussNorm (limSeq Dk - Laurent.cmul (d m) (limSeq U)) r = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun e he => by simpa using hbound e he)
      (gaussNorm_nonneg hr)
  exact sub_eq_zero.1 ((gaussNorm_eq_zero_iff hr hcr).1 h0)
end GroundTheory.PAdicHodge.Laurent
