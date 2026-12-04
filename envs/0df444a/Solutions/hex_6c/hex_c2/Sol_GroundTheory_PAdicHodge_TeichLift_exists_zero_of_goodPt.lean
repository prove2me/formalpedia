-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_zero_of_goodPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:59.353883+00:00
-- url     : https://prove2.me/submissions/a6699fe2-a60b-4a2c-92a4-1e23ac32a295

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_50.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_exists_next
import Theorems.hex_d3.hex_da.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_sub_of_prefix
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a2.hex_62.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_liftExt
import Theorems.hex_d8.hex_c8.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next_le
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_f8.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_of_coeff_close
import Theorems.hex_d4.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sum
import Theorems.hex_c2.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe_algebraMap
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [IsAlgClosed L] [CompleteSpace L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
  (h : 0 < r ∧ r < ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (hx : x ≠ 0) (hm : 1 ≤ T.mult x r) (P0 : T.GoodPt x r h) :
    ∃ (η : T.int) (hη : T.IsPrimOne η) (hrad : T.ptRad η = r),
      T.ptEval hη (hrad.trans_le h.2.le) x = 0 := by
  classical
  choose sF PF hrel hsr hJ hdec using T.exists_next h hx hm
  set pts : ℕ → T.GoodPt x r h := fun k => PF^[k] P0 with hpts
  have hpts_succ : ∀ k, pts (k + 1) = PF (pts k) := fun k =>
    Function.iterate_succ_apply' PF k P0
  set s : ℕ → L := fun k => sF (pts k)
  set N := T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x with hNdef
  have hNpos : 0 < N := T.extNorm_pos hx _
  set ε : ℕ → ℝ := fun k => ‖T.ptEval (pts k).hη ((pts k).hrad.trans_le h.2.le) x‖
  have hεnn : ∀ k, 0 ≤ ε k := fun k => norm_nonneg _
  have hεN : ∀ k, ε k < N := fun k => (pts k).hlt
  have hsr' : ∀ k, ‖s k‖ < r := fun k => hsr (pts k)
  have hdec' : ∀ k, ε (k + 1) ≤ ε k * max r (‖s k‖ / r) := fun k => by
    show ‖T.ptEval (pts (k + 1)).hη _ x‖ ≤ _
    have := hdec (pts k)
    rw [← hpts_succ] at this
    exact this
  have hmax : ∀ k, max r (‖s k‖ / r) < 1 := fun k =>
    max_lt (h.2.trans ρ0.2.2) ((div_lt_one h.1).2 (hsr' k))
  have hεmono : ∀ k, ε (k + 1) ≤ ε k := fun k =>
    (hdec' k).trans (mul_le_of_le_one_right (hεnn k) (hmax k).le)
  have hεle0 : ∀ k, ε k ≤ ε 0 := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hεmono k).trans ih

  set M : ℕ := (T.mult x r).toNat
  have hM : (M : ℤ) = T.mult x r := Int.toNat_of_nonneg (T.mult_nonneg x r)
  have hM1 : 1 ≤ M := by omega
  set q := ε 0 / N
  have hq0 : 0 ≤ q := div_nonneg (hεnn 0) hNpos.le
  have hq1 : q < 1 := (div_lt_one hNpos).2 (hεN 0)
  obtain ⟨lam0, hl0, hl1, hql⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ q < l ^ M := by
    set t := q ^ ((M : ℝ)⁻¹) with htdef
    have ht0 : 0 ≤ t := Real.rpow_nonneg hq0 _
    have ht1 : t < 1 := Real.rpow_lt_one hq0 hq1 (inv_pos.2 (by exact_mod_cast hM1))
    refine ⟨(t + 1) / 2, by linarith, by linarith, ?_⟩
    have htM : t ^ M = q := Real.rpow_inv_natCast_pow hq0 (by omega)
    rw [← htM]
    exact pow_lt_pow_left₀ (by linarith) ht0 (by omega)
  have ht_le : ∀ k, ‖s k‖ / r ≤ lam0 := by
    intro k
    by_contra hcon
    push_neg at hcon
    obtain ⟨J, hJ1, hJM, hJr⟩ := hJ (pts k)
    have hJM' : J ≤ M := by omega
    have ht1 : ‖s k‖ / r ≤ 1 := ((div_lt_one h.1).2 (hsr' k)).le
    have h1 : (‖s k‖ / r) ^ M ≤ (‖s k‖ / r) ^ J :=
      pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) h.1.le) ht1 hJM'
    have h2 : lam0 ^ M < (‖s k‖ / r) ^ M := pow_lt_pow_left₀ hcon hl0.le (by omega)
    have h3 : ε k / N ≤ q := div_le_div_of_nonneg_right (hεle0 k) hNpos.le
    have := hJr
    change (‖s k‖ / r) ^ J ≤ ε k / N at this
    linarith
  set lam := max r lam0
  have hlam1 : lam < 1 := max_lt (h.2.trans ρ0.2.2) hl1
  have hlam0 : 0 ≤ lam := le_max_of_le_left h.1.le
  have hεgeom : ∀ k, ε k ≤ lam ^ k * ε 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc ε (k + 1) ≤ ε k * max r (‖s k‖ / r) := hdec' k
        _ ≤ ε k * lam := mul_le_mul_of_nonneg_left (max_le_max le_rfl (ht_le k)) (hεnn k)
        _ ≤ lam ^ k * ε 0 * lam := mul_le_mul_of_nonneg_right ih hlam0
        _ = lam ^ (k + 1) * ε 0 := by ring
  set mu := lam ^ ((M : ℝ)⁻¹)
  have hmu0 : 0 ≤ mu := Real.rpow_nonneg hlam0 _
  have hmu1 : mu < 1 := Real.rpow_lt_one hlam0 hlam1 (inv_pos.2 (by exact_mod_cast hM1))
  have hmuM : mu ^ M = lam := Real.rpow_inv_natCast_pow hlam0 (by omega)
  have hs_geom : ∀ k, ‖s k‖ ≤ mu ^ k := by
    intro k
    obtain ⟨J, hJ1, hJM, hJr⟩ := hJ (pts k)
    have hJM' : J ≤ M := by omega
    change (‖s k‖ / r) ^ J ≤ ε k / N at hJr
    have ht1 : ‖s k‖ / r ≤ 1 := ((div_lt_one h.1).2 (hsr' k)).le
    have h1 : (‖s k‖ / r) ^ M ≤ lam ^ k := by
      calc (‖s k‖ / r) ^ M ≤ (‖s k‖ / r) ^ J := pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) h.1.le) ht1 hJM'
        _ ≤ ε k / N := hJr
        _ ≤ lam ^ k * ε 0 / N := div_le_div_of_nonneg_right (hεgeom k) hNpos.le
        _ = lam ^ k * q := by rw [mul_div_assoc]
        _ ≤ lam ^ k * 1 := mul_le_mul_of_nonneg_left hq1.le (pow_nonneg hlam0 k)
        _ = lam ^ k := mul_one _
    have h2 : ‖s k‖ / r ≤ mu ^ k := by
      by_contra hcon
      push_neg at hcon
      have := pow_lt_pow_left₀ hcon (pow_nonneg hmu0 k) (by omega : M ≠ 0)
      rw [← pow_mul, mul_comm, pow_mul, hmuM] at this
      linarith
    calc ‖s k‖ ≤ ‖s k‖ / r := le_div_self (norm_nonneg _) h.1 (h.2.trans ρ0.2.2).le
      _ ≤ mu ^ k := h2

  set S : ℕ → Γ := fun k => ∑ i ∈ Finset.range k, T.teich (s i) with hSdef
  have hs1 : ∀ k, ‖s k‖ ≤ 1 := fun k => ((hsr' k).trans (h.2.trans ρ0.2.2)).le
  have hSint : ∀ k, S k ∈ T.int := fun k =>
    Subring.sum_mem _ fun i _ => T.teich_mem_int (hs1 i)
  have hSsucc : ∀ k, S (k + 1) = S k + T.teich (s k) := fun k => by
    simp only [S, Finset.sum_range_succ]
  have hSpts : ∀ k, ((pts k).η : Γ) = P0.η - S k := by
    intro k
    induction k with
    | zero => simp [S, pts]
    | succ k ih =>
      rw [hpts_succ, hrel (pts k), ih, hSsucc]
      simp only [s]
      ring

  have hstep : ∀ n k, ‖T.coeff (S (k + 1)) n - T.coeff (S k) n‖ ≤
      (mu ^ coeffHolderExp p n) ^ k := by
    intro n k
    have hxp : T.PrefixLe (S k) n 1 := fun m _ => T.mem_int_iff.1 (hSint k) m
    have hyp : T.PrefixLe (T.teich (s k)) n ‖s k‖ := T.prefixLe_teich' (s k) n le_rfl
    have := T.norm_coeff_add_sub_le n (norm_nonneg _) (hs1 k) hxp hyp n le_rfl
    rw [Real.one_rpow, one_mul] at this
    rw [hSsucc]
    refine this.trans ?_
    obtain ⟨ht0, -⟩ := coeffHolderExp_pos_le_one (p := p) n
    calc ‖s k‖ ^ coeffHolderExp p n ≤ (mu ^ k) ^ coeffHolderExp p n :=
          Real.rpow_le_rpow (norm_nonneg _) (hs_geom k) ht0.le
      _ = (mu ^ coeffHolderExp p n) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hmu0, ← Real.rpow_mul hmu0,
            mul_comm]
  have hcauchy : ∀ n, CauchySeq (fun k => T.coeff (S k) n) := fun n => by
    obtain ⟨ht0, -⟩ := coeffHolderExp_pos_le_one (p := p) n
    refine cauchySeq_of_le_geometric (mu ^ coeffHolderExp p n) 1
      (Real.rpow_lt_one hmu0 hmu1 ht0) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev, one_mul]
    exact hstep n k
  choose a ha using fun n => cauchySeq_tendsto_of_complete (hcauchy n)
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := fun n =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (ha n))
      (Filter.Eventually.of_forall fun k => T.mem_int_iff.1 (hSint k) n)
  set X := T.ofCoeff a with hXdef
  have hXc : ∀ n, T.coeff X n = a n := fun n => by rw [hXdef, coeff_ofCoeff]
  have hXint : X ∈ T.int := T.mem_int_iff.2 fun n => by rw [hXc]; exact ha1 n

  set δ := r * lam0
  have hsδ : ∀ i, ‖s i‖ ≤ δ := fun i => by
    have := ht_le i
    rw [div_le_iff₀ h.1] at this
    show ‖s i‖ ≤ r * lam0
    linarith
  have hδ0 : 0 ≤ δ := mul_nonneg h.1.le hl0.le
  have hSpre : ∀ k, T.PrefixLe (S k) 1 δ := fun k =>
    T.prefixLe_sum _ _ hδ0 fun i _ => T.prefixLe_teich' (s i) 1 (hsδ i)
  have hXpre : T.PrefixLe X 1 δ := fun m hm => by
    rw [hXc]
    exact le_of_tendsto ((continuous_norm.tendsto _).comp (ha m))
      (Filter.Eventually.of_forall fun k => hSpre k m hm)
  have hδr : δ < T.ptRad P0.η := by
    rw [P0.hrad]; show r * lam0 < r; nlinarith [h.1]
  obtain ⟨hξi, hradi'⟩ := T.isPrimOne_sub_of_prefix P0.hη (Y := ⟨X, hXint⟩) hδ0 hδr hXpre
  set ξi : T.int := P0.η - ⟨X, hXint⟩ with hξidef
  have hradi : T.ptRad ξi = r := hradi'.trans P0.hrad
  have hri : T.ptRad ξi ≤ ρ0 := hradi.trans_le h.2.le
  have hIoci : T.ptRadIoc hξi hri = ⟨r, h.1, h.2.le⟩ := Subtype.ext hradi

  have hr1 : r < 1 := h.2.trans ρ0.2.2
  have hDint : ∀ k, X - S k ∈ T.int := fun k => sub_mem hXint (hSint k)
  set G : ℕ → ℝ := fun k => gaussNorm (T.zcoeff (X - S k)) r
  have hG : Tendsto G atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    set e' := min e 1 / 2 with he'
    have he'0 : 0 < e' := by positivity
    have he'1 : e' < 1 := by
      have := min_le_right e 1; rw [he']; linarith
    have he'e : e' < e := by
      have := min_le_left e 1; rw [he']; linarith
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one he'0 hr1
    set tol := e' ^ (p ^ n0 : ℕ)
    have htol0 : 0 < tol := by positivity
    have htol1 : tol ≤ 1 := pow_le_one₀ he'0.le he'1.le
    have htole : tol ^ ((p ^ n0 : ℕ) : ℝ)⁻¹ = e' :=
      Real.pow_rpow_inv_natCast he'0.le (pow_ne_zero _ hp.out.ne_zero)
    have hev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (n0 + 1), ‖a i - T.coeff (S k) i‖ < tol := by
      refine (Finset.eventually_all _).2 fun i _ => ?_
      have := (ha i).eventually (Metric.ball_mem_nhds (a i) htol0)
      filter_upwards [this] with k hk
      rw [dist_eq_norm, norm_sub_rev] at hk
      exact hk
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussNorm_nonneg h.1)]
    have hpre := T.prefixLe_sub_of_coeff_close (u := X) (v := S k) (n := n0) htol0.le htol1
      (fun i _ => by rw [hXc]; exact ha1 i) (fun i _ => T.mem_int_iff.1 (hSint k) i)
      (fun i hi => by rw [hXc]; exact (hK k hk i (Finset.mem_range.2 (by omega))).le)
    rw [Real.one_rpow, one_mul, htole] at hpre
    refine lt_of_le_of_lt (gaussNorm_le fun n => ?_) he'e
    rcases lt_or_ge n 0 with hn | hn
    · rw [T.zcoeff_of_neg _ hn, norm_zero, zero_mul]; exact he'0.le
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [T.zcoeff_natCast, zpow_natCast]
    by_cases hmn : m ≤ n0
    · calc ‖T.coeff (X - S k) m‖ * r ^ m ≤ ‖T.coeff (X - S k) m‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h.1.le hr1.le) (norm_nonneg _)
        _ ≤ e' := by rw [mul_one]; exact hpre m hmn
    · have hc1 : ‖T.coeff (X - S k) m‖ ≤ 1 := T.mem_int_iff.1 (hDint k) m
      calc ‖T.coeff (X - S k) m‖ * r ^ m ≤ 1 * r ^ m :=
            mul_le_mul_of_nonneg_right hc1 (pow_nonneg h.1.le m)
        _ ≤ r ^ n0 := by rw [one_mul]; exact pow_le_pow_of_le_one h.1.le hr1.le (by omega)
        _ ≤ e' := hn0.le

  have hbound : ∀ k, ‖T.ptEval hξi hri x‖ ≤ max (ε k) (G k * (N / r)) := by
    intro k
    have hrk : T.ptRad (pts k).η ≤ ρ0 := (pts k).hrad.trans_le h.2.le
    set D := T.divStep (pts k).hη hrk x
    have h1 : ‖T.ptEval hξi hri (T.liftExt ρ0 D.z D.hV)‖ ≤ ε k := by
      refine (T.norm_ptEval_le hξi hri _).trans ?_
      rw [T.extNorm_liftExt _ _ D.hred, D.hz]
    have h2 : ‖T.ptEval hξi hri (T.ξExt (pts k).η ρ0)‖ ≤ G k := by
      rw [ξExt, T.ptEval_coe_algebraMap hξi hri]
      have hr0' := T.ptRad_pos' hξi
      have hr1' := T.ptRad_lt_one' hξi
      have hdiff : ((pts k).η : Γ) = (ξi : Γ) + (X - S k) := by
        rw [hSpts k, hξidef]; push_cast; ring
      rw [hdiff, T.ptE_add hξi (T.convergesAt_of_mem_int ξi.2 hr0' hr1')
        (T.convergesAt_of_mem_int (hDint k) hr0' hr1'), T.ptE_ξ hξi, zero_add]
      refine (T.norm_ptE_le hξi (T.convergesAt_of_mem_int (hDint k) hr0' hr1')).trans ?_
      rw [hradi]
    have h3 : ‖T.ptEval hξi hri D.next‖ ≤ N / r := by
      refine (T.norm_ptEval_le hξi hri _).trans ?_
      rw [hIoci]
      have := T.extNorm_next_le (hξ := (pts k).hη) (hr := hrk) x
      have hIock : T.ptRadIoc (pts k).hη hrk = ⟨r, h.1, h.2.le⟩ := Subtype.ext (pts k).hrad
      rw [hIock, (pts k).hrad] at this
      rw [le_div_iff₀ h.1, mul_comm]
      exact this
    have e := D.eq
    rw [e, map_add, map_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 ?_)
    rw [norm_mul]
    exact mul_le_mul h2 h3 (norm_nonneg _) (gaussNorm_nonneg h.1)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const (ε 0)
    rw [zero_mul] at this
    exact squeeze_zero hεnn hεgeom this
  have hmaxlim : Tendsto (fun k => max (ε k) (G k * (N / r))) atTop (𝓝 0) := by
    have := hεlim.max (hG.mul_const (N / r))
    rwa [zero_mul, max_self] at this
  have hz : ‖T.ptEval hξi hri x‖ = 0 :=
    le_antisymm (ge_of_tendsto' hmaxlim hbound) (norm_nonneg _)
  exact ⟨ξi, hξi, hradi, norm_eq_zero.1 hz⟩
end GroundTheory.PAdicHodge.TeichLift
