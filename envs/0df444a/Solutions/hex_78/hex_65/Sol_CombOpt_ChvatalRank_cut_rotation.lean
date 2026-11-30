-- Prove2me | solution 1 for CombOpt.ChvatalRank.cut_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:33.590065+00:00
-- url     : https://prove2.me/submissions/7d8f371d-b907-476b-965f-044e610577f6

import Mathlib
import Definitions.hex_49.hex_40.Def_CombOpt_ChvatalRank_IsFace
import Definitions.hex_d9.hex_a0.Def_CombOpt_ChvatalRank_IsGomoryChvatalCut
import Definitions.hex_ed.hex_e6.Def_CombOpt_ChvatalRank_IsRationalPolytope
import Theorems.hex_45.hex_4f.Thm_LinearOptimization_farkas_inequality_form

open Matrix
namespace CombOpt.ChvatalRank

lemma ro_cont_dot {n : ℕ} (c : Fin n → ℝ) : Continuous (fun x : Fin n → ℝ => c ⬝ᵥ x) :=
  continuous_const.dotProduct continuous_id

lemma ro_lambda {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w c : Fin n → ℝ} {l d d'' : ℝ}
    (hSl : ∀ y ∈ S, w ⬝ᵥ y ≤ l) (hd : ∀ y ∈ S, w ⬝ᵥ y = l → c ⬝ᵥ y ≤ d) (hdd : d < d'') :
    ∃ lam : ℕ, ∀ y ∈ S, c ⬝ᵥ y + lam * (w ⬝ᵥ y) ≤ d'' + lam * l := by
  set K := S ∩ {y | d'' ≤ c ⬝ᵥ y} with hKdef
  have hK : IsCompact K := hS.inter_right (isClosed_le continuous_const (ro_cont_dot c))
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, fun y hy => ?_⟩
    have hyK : y ∉ K := by rw [hKe]; exact fun h => h
    have : ¬ d'' ≤ c ⬝ᵥ y := fun h => hyK ⟨hy, h⟩
    push_cast; linarith
  · obtain ⟨y0, hy0K, hy0min⟩ := hK.exists_isMinOn hKne
      (f := fun y => l - w ⬝ᵥ y) (continuous_const.sub (ro_cont_dot w)).continuousOn
    obtain ⟨y1, hy1K, hy1max⟩ := hK.exists_isMaxOn hKne (ro_cont_dot c).continuousOn
    have hμ : 0 < l - w ⬝ᵥ y0 := by
      have h1 := hSl y0 hy0K.1
      rcases lt_or_eq_of_le h1 with h | h
      · linarith
      · exfalso
        have h3 := hd y0 hy0K.1 h
        have h4 := hy0K.2
        simp only [Set.mem_ofPred_eq] at h4
        linarith
    obtain ⟨lam, hlam⟩ := exists_nat_ge ((c ⬝ᵥ y1 - d'') / (l - w ⬝ᵥ y0))
    refine ⟨lam, fun y hy => ?_⟩
    by_cases hyK : d'' ≤ c ⬝ᵥ y
    · have h1 : l - w ⬝ᵥ y0 ≤ l - w ⬝ᵥ y := hy0min ⟨hy, hyK⟩
      have h2 : c ⬝ᵥ y ≤ c ⬝ᵥ y1 := hy1max ⟨hy, hyK⟩
      have h3 : c ⬝ᵥ y1 - d'' ≤ lam * (l - w ⬝ᵥ y0) := by rwa [div_le_iff₀ hμ] at hlam
      have h4 : (lam : ℝ) * (l - w ⬝ᵥ y0) ≤ lam * (l - w ⬝ᵥ y) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      nlinarith
    · push Not at hyK
      have h5 := hSl y hy
      have : (0 : ℝ) ≤ lam * (l - w ⬝ᵥ y) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith

lemma ro_scale (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ k : ℤ, (N : ℝ) * (q : ℝ) = k := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * q.num, ?_⟩
  have h1 : ((q.den * c : ℕ) : ℚ) * q = ((c * q.num : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm (q.den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]
  have h2 := congrArg (fun r : ℚ => (r : ℝ)) h1
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h2
  rw [h2]

lemma ro_face_integral {m n : ℕ} (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ)
    {w : Fin n → ℝ} {t0 : ℝ}
    (hval : IsValid (RobustToDynamics.polyhedron (Aq.map (Rat.cast : ℚ → ℝ)) (fun i => (bq i : ℝ)))
      w t0)
    (hne : (RobustToDynamics.polyhedron (Aq.map (Rat.cast : ℚ → ℝ)) (fun i => (bq i : ℝ)) ∩
      {x | w ⬝ᵥ x = t0}).Nonempty) :
    ∃ (w' : Fin n → ℝ) (l : ℤ), IsIntegralVector w' ∧
      (∀ x ∈ RobustToDynamics.polyhedron (Aq.map (Rat.cast : ℚ → ℝ)) (fun i => (bq i : ℝ)),
        w' ⬝ᵥ x ≤ l) ∧
      ∀ x ∈ RobustToDynamics.polyhedron (Aq.map (Rat.cast : ℚ → ℝ)) (fun i => (bq i : ℝ)),
        (w' ⬝ᵥ x = l ↔ w ⬝ᵥ x = t0) := by
  classical
  set A : Matrix (Fin m) (Fin n) ℝ := Aq.map (Rat.cast : ℚ → ℝ) with hA
  set b : Fin m → ℝ := fun i => (bq i : ℝ) with hb
  obtain ⟨x0, hx0P, hx0w⟩ := hne
  obtain ⟨p, hp, hpw, hpb⟩ :=
    (LinearOptimization.farkas_inequality_form A b w t0 ⟨x0, hx0P⟩).mp (fun x hx => hval x hx)
  have hwx : ∀ x : Fin n → ℝ, w ⬝ᵥ x = ∑ i, p i * (A *ᵥ x) i := by
    intro x
    rw [← hpw]
    simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hx0P' : A *ᵥ x0 ≤ b := hx0P
  have hpbt : ∑ i, p i * b i = t0 := by
    apply le_antisymm hpb
    rw [← show w ⬝ᵥ x0 = t0 from hx0w, hwx]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx0P' i) (hp i)
  set I := Finset.univ.filter (fun i => 0 < p i) with hI
  set W : Fin n → ℚ := fun j => ∑ i ∈ I, Aq i j with hW
  set L : ℚ := ∑ i ∈ I, bq i with hL
  set N : ℕ := (∏ j, (W j).den) * L.den with hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Nat.mul_pos (Finset.prod_pos fun j _ => (W j).den_pos) L.den_pos
    exact_mod_cast this
  obtain ⟨l, hl⟩ := ro_scale L N (dvd_mul_left _ _)
  refine ⟨fun j => (N : ℝ) * (W j : ℝ), l, ?_, ?_⟩
  · intro j
    exact ro_scale (W j) N (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hw'x : ∀ x : Fin n → ℝ, (fun j => (N : ℝ) * (W j : ℝ)) ⬝ᵥ x = N * ∑ i ∈ I, (A *ᵥ x) i := by
    intro x
    simp only [dotProduct, mulVec, hW, hA, Matrix.map_apply, Rat.cast_sum, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlb : (l : ℝ) = N * ∑ i ∈ I, b i := by
    rw [← hl, hL, Rat.cast_sum]
  have hsum_le : ∀ x ∈ RobustToDynamics.polyhedron A b, ∑ i ∈ I, (A *ᵥ x) i ≤ ∑ i ∈ I, b i :=
    fun x hx => Finset.sum_le_sum fun i _ => (show A *ᵥ x ≤ b from hx) i
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hw'x, hlb]
    exact mul_le_mul_of_nonneg_left (hsum_le x hx) hNpos.le
  · have hx' : A *ᵥ x ≤ b := hx
    have e1 : (fun j => (N : ℝ) * (W j : ℝ)) ⬝ᵥ x = l ↔ ∀ i ∈ I, (A *ᵥ x) i = b i := by
      rw [hw'x, hlb]
      constructor
      · intro h
        have h1 : ∑ i ∈ I, (A *ᵥ x) i = ∑ i ∈ I, b i := mul_left_cancel₀ hNpos.ne' h
        have h2 : ∑ i ∈ I, (b i - (A *ᵥ x) i) = 0 := by rw [Finset.sum_sub_distrib, h1, sub_self]
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hx' i))] at h2
        exact fun i hi => (sub_eq_zero.mp (h2 i hi)).symm
      · intro h
        rw [Finset.sum_congr rfl h]
    have e2 : w ⬝ᵥ x = t0 ↔ ∀ i ∈ I, (A *ᵥ x) i = b i := by
      rw [hwx, ← hpbt]
      constructor
      · intro h
        have h2 : ∑ i, p i * (b i - (A *ᵥ x) i) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
        rw [Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (hx' i)))] at h2
        intro i hi
        have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
        have := h2 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp this with h3 | h3
        · exact absurd h3 hpi.ne'
        · exact (sub_eq_zero.mp h3).symm
      · intro h
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < p i
        · rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
        · have : p i = 0 := le_antisymm (not_lt.mp hi) (hp i)
          rw [this, zero_mul, zero_mul]
    rw [e1, e2]

theorem ro_cut_rotation {n : ℕ} {F P : Set (Fin n → ℝ)} (hP : IsRationalPolytope P)
    (hF : IsFace F P) {c : Fin n → ℝ} {t : ℝ} (hcut : IsGomoryChvatalCut F c t) :
    ∃ (c' : Fin n → ℝ) (t' : ℝ), IsGomoryChvatalCut P c' t' ∧
      F ∩ {x | c' ⬝ᵥ x ≤ t'} = F ∩ {x | c ⬝ᵥ x ≤ t} := by
  obtain ⟨⟨m, Aq, bq, hPeq⟩, _, lo, up, hlu⟩ := hP
  rcases hF with rfl | rfl | ⟨w, t0, _, hval, hne, rfl⟩
  · refine ⟨0, 0, ⟨fun i => ⟨0, by simp⟩, 0, fun x _ => by simp, by simp⟩, by simp⟩
  · exact ⟨c, t, hcut, rfl⟩
  · subst hPeq
    set A : Matrix (Fin m) (Fin n) ℝ := Aq.map (Rat.cast : ℚ → ℝ) with hA
    set b : Fin m → ℝ := fun i => (bq i : ℝ) with hb
    have hclosed : IsClosed (RobustToDynamics.polyhedron A b) :=
      isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
    have hcomp : IsCompact (RobustToDynamics.polyhedron A b) :=
      (isCompact_Icc (a := lo) (b := up)).of_isClosed_subset hclosed (fun x hx => hlu x hx)
    obtain ⟨w', l, hw', hle, hiff⟩ := ro_face_integral Aq bq hval hne
    obtain ⟨hc, d, hd, rfl⟩ := hcut
    set d'' : ℝ := (d + ⌊d⌋ + 1) / 2 with hd''
    have hfl1 := Int.floor_le d
    have hfl2 := Int.lt_floor_add_one d
    have hfl : ⌊d''⌋ = ⌊d⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    have hdd : d < d'' := by linarith
    obtain ⟨lam, hlam⟩ := ro_lambda hcomp hle
      (fun y hy hyl => hd y ⟨hy, (hiff y hy).mp hyl⟩) hdd
    have hcast : (lam : ℝ) * (l : ℝ) = ((lam * l : ℤ) : ℝ) := by push_cast; ring
    refine ⟨c + (lam : ℝ) • w', ((⌊d''⌋ + lam * l : ℤ) : ℝ), ⟨?_, d'' + lam * l, ?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b', hb'⟩ := hw' i
      exact ⟨a + lam * b', by simp [ha, hb']⟩
    · intro y hy
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact hlam y hy
    · rw [hcast, Int.floor_add_intCast]
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxF, hx⟩
        refine ⟨hxF, ?_⟩
        have hxl : w' ⬝ᵥ x = l := (hiff x hxF.1).mpr hxF.2
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxl, hfl] at hx
        push_cast at hx
        linarith
      · rintro ⟨hxF, hx⟩
        refine ⟨hxF, ?_⟩
        have hxl : w' ⬝ᵥ x = l := (hiff x hxF.1).mpr hxF.2
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxl, hfl]
        push_cast
        linarith

end CombOpt.ChvatalRank

theorem solution {n : ℕ} {F P : Set (Fin n → ℝ)} (hP : CombOpt.ChvatalRank.IsRationalPolytope P)
    (hF : CombOpt.ChvatalRank.IsFace F P)
    {c : Fin n → ℝ} {t : ℝ} (hcut : CombOpt.ChvatalRank.IsGomoryChvatalCut F c t) :
    ∃ (c' : Fin n → ℝ) (t' : ℝ), CombOpt.ChvatalRank.IsGomoryChvatalCut P c' t' ∧
      F ∩ {x | c' ⬝ᵥ x ≤ t'} = F ∩ {x | c ⬝ᵥ x ≤ t} :=
  CombOpt.ChvatalRank.ro_cut_rotation hP hF hcut
