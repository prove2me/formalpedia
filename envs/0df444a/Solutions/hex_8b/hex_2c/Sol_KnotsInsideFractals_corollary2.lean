-- Prove2me | solution 1 for KnotsInsideFractals.corollary2
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T02:55:58.750365+00:00
-- url     : https://prove2.me/submissions/50aec3aa-31d3-46bf-9573-7dc97136c3f0

import Mathlib
import Definitions.hex_f9.hex_28.Def_KnotsInsideFractals_fractals
import Definitions.hex_d2.hex_db.Def_KnotsInsideFractals_knots

open Set KnotsInsideFractals

namespace Sol_KIF_c2

/-- `id + h` is a homeomorphism when `h` is a contraction. -/
lemma homeo_of_contr (h : R3 → R3) (c : NNReal) (hc : c < 1) (hh : LipschitzWith c h) :
    Function.Bijective (fun x => x + h x) ∧
      Continuous (Function.invFun (fun x => x + h x)) := by
  have hA : ApproximatesLinearOn (fun x => x + h x)
      ((ContinuousLinearEquiv.refl ℝ R3 : R3 →L[ℝ] R3)) univ c := by
    intro x _ y _
    have : x + h x - (y + h y) - ((ContinuousLinearEquiv.refl ℝ R3 : R3 →L[ℝ] R3)) (x - y)
        = h x - h y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]; abel
    rw [this, ← dist_eq_norm, ← dist_eq_norm]
    exact hh.dist_le_mul x y
  have hN : c < (‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊)⁻¹ := by
    have : ‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊ = 1 := by
      simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
      exact ContinuousLinearMap.nnnorm_id
    rw [this, inv_one]; exact hc
  let e := ApproximatesLinearOn.toHomeomorph _ hA (Or.inr hN)
  have he : ⇑e = fun x => x + h x := rfl
  have hb : Function.Bijective (fun x => x + h x) := he ▸ e.bijective
  refine ⟨hb, ?_⟩
  have : Function.invFun (fun x => x + h x) = e.symm := by
    funext y
    apply hb.1
    have h1 := Function.invFun_eq (hb.2 y)
    have h2 : e (e.symm y) = y := e.apply_symm_apply y
    rw [he] at h2
    exact h1.trans h2.symm
  rw [this]; exact e.symm.continuous


section geom
variable {m : ℕ} (hm0 : 0 < m)

/-- point at parameter `s` on edge `j`. -/
noncomputable def pt (v : Fin m → R3) (j : Fin m) (s : ℝ) : R3 :=
  (1 - s) • v j + s • v (next hm0 j)

lemma pt_mem_edge (v : Fin m → R3) (j : Fin m) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    pt hm0 v j s ∈ edge v hm0 j := by
  unfold edge; rw [segment_eq_image]; exact ⟨s, hs, rfl⟩

lemma edge_eq (v : Fin m → R3) (j : Fin m) :
    edge v hm0 j = pt hm0 v j '' Icc 0 1 := by
  unfold edge; rw [segment_eq_image]; rfl

lemma pt_add (v d : Fin m → R3) (j : Fin m) (s : ℝ) :
    pt hm0 v j s + pt hm0 d j s = pt hm0 (v + d) j s := by
  simp only [pt, Pi.add_apply, smul_add]; abel

lemma pt_zero (v : Fin m → R3) (j : Fin m) : pt hm0 v j 0 = v j := by
  simp [pt]

lemma pt_sub_same (v : Fin m → R3) (j : Fin m) (s t : ℝ) :
    pt hm0 v j s - pt hm0 v j t = (s - t) • (v (next hm0 j) - v j) := by
  simp only [pt, sub_smul, smul_sub, one_smul]; abel

lemma norm_pt_le (d : Fin m → R3) (D : ℝ) (hd : ∀ l, ‖d l‖ ≤ D) (j : Fin m) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : ‖pt hm0 d j s‖ ≤ D := by
  unfold pt
  calc ‖(1 - s) • d j + s • d (next hm0 j)‖ ≤ ‖(1 - s) • d j‖ + ‖s • d (next hm0 j)‖ :=
        norm_add_le _ _
    _ = (1 - s) * ‖d j‖ + s * ‖d (next hm0 j)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
          Real.norm_of_nonneg hs.1]
    _ ≤ (1 - s) * D + s * D := by
        gcongr
        · linarith [hs.2]
        · exact hd _
        · exact hs.1
        · exact hd _
    _ = D := by ring

lemma norm_sub_le2 (d : Fin m → R3) (D : ℝ) (hd : ∀ l, ‖d l‖ ≤ D) (a b : Fin m) :
    ‖d a - d b‖ ≤ 2 * D := by
  have := norm_sub_le (d a) (d b); linarith [hd a, hd b]


lemma angle (p q : R3) (hpq : ∀ a ∈ Icc (0:ℝ) 1, a • p = (1 - a) • q → False) :
    ∃ c > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → c * (a + b) ≤ ‖a • p - b • q‖ := by
  set f : ℝ → ℝ := fun a => ‖a • p - (1 - a) • q‖ with hf
  have hfc : Continuous f := by fun_prop
  obtain ⟨a0, ha0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hfc.continuousOn
  refine ⟨f a0, ?_, ?_⟩
  · simp only [hf, gt_iff_lt]
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h => hpq a0 ha0 h
  · intro a b ha hb
    rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · set r := a + b
      have ha' : a / r ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg ha hpos.le, (div_le_one hpos).2 (by linarith)⟩
      have h1 : 1 - a / r = b / r := by field_simp; ring
      have hm := hmin ha'
      simp only [mem_ofPred_eq, hf] at hm
      have : a • p - b • q = r • ((a / r) • p - (1 - a / r) • q) := by
        rw [h1, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne']
      rw [this, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm]
      exact mul_le_mul_of_nonneg_left hm hpos.le

variable (v : Fin m → R3) (inj : Function.Injective v) (hne : ∀ i, next hm0 i ≠ i)
  (simple' : ∀ i j : Fin m, i ≠ j → edge v hm0 i ∩ edge v hm0 j ⊆
    if next hm0 i = j then {v j} else if next hm0 j = i then {v i} else ∅)
include inj hne simple'

lemma bound_adj (j k : Fin m) (hjk : j ≠ k) (hn : next hm0 j = k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Fin m → R3) (D : ℝ), 0 ≤ D → (∀ l, ‖d l‖ ≤ D) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖pt hm0 d j s - pt hm0 d k t‖ ≤ C * D * ‖pt hm0 v j s - pt hm0 v k t‖ := by
  have hp : v j - v k ≠ 0 := sub_ne_zero.2 (fun h => hjk (inj h))
  have hq : v (next hm0 k) - v k ≠ 0 := sub_ne_zero.2 (fun h => hne k (inj h))
  obtain ⟨c, hc, hcb⟩ := angle (v j - v k) (v (next hm0 k) - v k) (by
    intro a ha heq
    have hz1 : v k + a • (v j - v k) = pt hm0 v j (1 - a) := by
      simp only [pt, hn, sub_sub_cancel, smul_sub, sub_smul, one_smul]; abel
    have hz2 : v k + a • (v j - v k) = pt hm0 v k (1 - a) := by
      rw [heq]; simp only [pt, smul_sub, sub_smul, one_smul]; abel
    have hmem : v k + a • (v j - v k) ∈ edge v hm0 j ∩ edge v hm0 k := by
      have h1a : 1 - a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      exact ⟨hz1 ▸ pt_mem_edge hm0 v j h1a, hz2 ▸ pt_mem_edge hm0 v k h1a⟩
    have := simple' j k hjk hmem
    rw [if_pos hn, mem_singleton_iff, add_eq_left, smul_eq_zero] at this
    rcases this with h | h
    · subst h
      simp only [zero_smul, sub_zero, one_smul] at heq
      exact hq heq.symm
    · exact hp h)
  refine ⟨2 / c, by positivity, ?_⟩
  intro d D hD hd s hs t ht
  have e1 : pt hm0 v j s - pt hm0 v k t = (1 - s) • (v j - v k) - t • (v (next hm0 k) - v k) := by
    simp only [pt, hn, smul_sub, sub_smul, one_smul]; abel
  have e2 : pt hm0 d j s - pt hm0 d k t =
      (1 - s) • (d j - d k) - t • (d (next hm0 k) - d k) := by
    simp only [pt, hn, smul_sub, sub_smul, one_smul]; abel
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have key := hcb (1 - s) t hs1 ht.1
  rw [e1, e2]
  calc ‖(1 - s) • (d j - d k) - t • (d (next hm0 k) - d k)‖
      ≤ ‖(1 - s) • (d j - d k)‖ + ‖t • (d (next hm0 k) - d k)‖ := norm_sub_le _ _
    _ = (1 - s) * ‖d j - d k‖ + t * ‖d (next hm0 k) - d k‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg ht.1]
    _ ≤ (1 - s) * (2 * D) + t * (2 * D) := by
        gcongr
        · exact norm_sub_le2 d D hd _ _
        · exact ht.1
        · exact norm_sub_le2 d D hd _ _
    _ = 2 / c * D * (c * ((1 - s) + t)) := by field_simp
    _ ≤ 2 / c * D * ‖(1 - s) • (v j - v k) - t • (v (next hm0 k) - v k)‖ := by
        gcongr

omit inj hne in
lemma bound_far (j k : Fin m) (hjk : j ≠ k) (h1 : next hm0 j ≠ k) (h2 : next hm0 k ≠ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Fin m → R3) (D : ℝ), 0 ≤ D → (∀ l, ‖d l‖ ≤ D) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖pt hm0 d j s - pt hm0 d k t‖ ≤ C * D * ‖pt hm0 v j s - pt hm0 v k t‖ := by
  set f : ℝ × ℝ → ℝ := fun st => ‖pt hm0 v j st.1 - pt hm0 v k st.2‖ with hf
  have hfc : Continuous f := by simp only [hf, pt]; fun_prop
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)) hfc.continuousOn
  have hpos : 0 < f x0 := by
    simp only [hf]
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hmem : pt hm0 v j x0.1 ∈ edge v hm0 j ∩ edge v hm0 k :=
      ⟨pt_mem_edge hm0 v j hx0.1, heq ▸ pt_mem_edge hm0 v k hx0.2⟩
    have := simple' j k hjk hmem
    rw [if_neg h1, if_neg h2] at this
    exact this
  refine ⟨2 / f x0, by positivity, ?_⟩
  intro d D hD hd s hs t ht
  have hm := hmin (show (s, t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from ⟨hs, ht⟩)
  simp only [mem_ofPred_eq] at hm
  calc ‖pt hm0 d j s - pt hm0 d k t‖ ≤ ‖pt hm0 d j s‖ + ‖pt hm0 d k t‖ := norm_sub_le _ _
    _ ≤ D + D := add_le_add (norm_pt_le hm0 d D hd j hs) (norm_pt_le hm0 d D hd k ht)
    _ = 2 / f x0 * D * f x0 := by field_simp; ring
    _ ≤ 2 / f x0 * D * f (s, t) := by gcongr
    _ = 2 / f x0 * D * ‖pt hm0 v j s - pt hm0 v k t‖ := rfl


omit simple' in
lemma bound_same (j : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Fin m → R3) (D : ℝ), 0 ≤ D → (∀ l, ‖d l‖ ≤ D) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖pt hm0 d j s - pt hm0 d j t‖ ≤ C * D * ‖pt hm0 v j s - pt hm0 v j t‖ := by
  have hl : 0 < ‖v (next hm0 j) - v j‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h => hne j (inj h)))
  refine ⟨2 / ‖v (next hm0 j) - v j‖, by positivity, ?_⟩
  intro d D hD hd s _ t _
  rw [pt_sub_same, pt_sub_same, norm_smul, norm_smul]
  calc ‖s - t‖ * ‖d (next hm0 j) - d j‖ ≤ ‖s - t‖ * (2 * D) := by
        gcongr; exact norm_sub_le2 d D hd _ _
    _ = 2 / ‖v (next hm0 j) - v j‖ * D * (‖s - t‖ * ‖v (next hm0 j) - v j‖) := by
        field_simp

lemma bound_pair (j k : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Fin m → R3) (D : ℝ), 0 ≤ D → (∀ l, ‖d l‖ ≤ D) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖pt hm0 d j s - pt hm0 d k t‖ ≤ C * D * ‖pt hm0 v j s - pt hm0 v k t‖ := by
  by_cases hjk : j = k
  · subst hjk; exact bound_same hm0 v inj hne j
  by_cases h1 : next hm0 j = k
  · exact bound_adj hm0 v inj hne simple' j k hjk h1
  by_cases h2 : next hm0 k = j
  · obtain ⟨C, hC0, hC⟩ := bound_adj hm0 v inj hne simple' k j (Ne.symm hjk) h2
    refine ⟨C, hC0, fun d D hD hd s hs t ht => ?_⟩
    rw [norm_sub_rev, norm_sub_rev (pt hm0 v j s)]
    exact hC d D hD hd t ht s hs
  · exact bound_far hm0 v simple' j k hjk h1 h2

lemma bound_unif :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j k : Fin m) (d : Fin m → R3) (D : ℝ), 0 ≤ D → (∀ l, ‖d l‖ ≤ D) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖pt hm0 d j s - pt hm0 d k t‖ ≤ C * D * ‖pt hm0 v j s - pt hm0 v k t‖ := by
  choose C hC0 hC using bound_pair hm0 v inj hne simple'
  refine ⟨∑ j, ∑ k, C j k, Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hC0 j k)), ?_⟩
  intro j k d D hD hd s hs t ht
  have hle : C j k ≤ ∑ j, ∑ k, C j k :=
    (Finset.single_le_sum (fun k _ => hC0 j k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, C j k)
        (fun j _ => Finset.sum_nonneg (fun k _ => hC0 j k)) (Finset.mem_univ j))
  refine (hC j k d D hD hd s hs t ht).trans ?_
  gcongr

end geom


lemma move (K : PolygonalKnot) : ∃ L : PolygonalKnot,
    (∀ j i, L.v j i ∈ range (Rat.cast : ℚ → ℝ)) ∧ AmbientIsotopic K.set L.set := by
  have hm0 : 0 < K.m := by have := K.hm; omega
  have hne : ∀ i, next hm0 i ≠ i := by
    intro i h
    have h' := congrArg Fin.val h
    simp only [next] at h'
    have hi := i.isLt
    have h3 := K.hm
    rcases Nat.lt_or_ge (i.val + 1) K.m with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h'; omega
    · have heq : i.val + 1 = K.m := by omega
      rw [heq, Nat.mod_self] at h'; omega
  have simple' : ∀ i j : Fin K.m, i ≠ j → edge K.v hm0 i ∩ edge K.v hm0 j ⊆
      if next hm0 i = j then {K.v j} else if next hm0 j = i then {K.v i} else ∅ := K.simple
  obtain ⟨C, hC0, hC⟩ := bound_unif hm0 K.v K.inj hne simple'
  set η : ℝ := 1 / (2 * (C + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hCη : C * η < 1 := by
    rw [hη, mul_one_div, div_lt_one (by positivity)]; linarith
  have hq : ∀ j i, ∃ q : ℚ, |(q:ℝ) - K.v j i| < η := by
    intro j i
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show K.v j i - η < K.v j i + η by linarith)
    exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  set w : Fin K.m → R3 := fun j i => (q j i : ℝ) with hw
  set d : Fin K.m → R3 := w - K.v with hd
  have hdη : ∀ l, ‖d l‖ ≤ η := by
    intro l
    refine (pi_norm_le_iff_of_nonneg hηpos.le).2 (fun i => ?_)
    simp only [hd, Pi.sub_apply, hw, Real.norm_eq_abs]
    exact (hq l i).le
  have hwvd : w = K.v + d := by simp [hd]
  have hrep : ∀ j s k t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
      pt hm0 K.v j s = pt hm0 K.v k t → pt hm0 d j s = pt hm0 d k t := by
    intro j s k t hs ht he
    have := hC j k d η hηpos.le hdη s hs t ht
    rw [he, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  classical
  let g0 : R3 → R3 := fun x =>
    if hx : ∃ p : Fin K.m × ℝ, p.2 ∈ Icc (0:ℝ) 1 ∧ pt hm0 K.v p.1 p.2 = x then
      pt hm0 d hx.choose.1 hx.choose.2 else 0
  have hg0 : ∀ j s, s ∈ Icc (0:ℝ) 1 → g0 (pt hm0 K.v j s) = pt hm0 d j s := by
    intro j s hs
    have hx : ∃ p : Fin K.m × ℝ, p.2 ∈ Icc (0:ℝ) 1 ∧ pt hm0 K.v p.1 p.2 = pt hm0 K.v j s :=
      ⟨(j, s), hs, rfl⟩
    simp only [g0, dif_pos hx]
    exact hrep _ _ _ _ hx.choose_spec.1 hs hx.choose_spec.2
  have hKset : K.set = ⋃ j, edge K.v hm0 j := rfl
  have hlip : LipschitzOnWith ⟨C * η, by positivity⟩ g0 K.set := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hKset] at hx hy
    simp only [edge_eq hm0, mem_iUnion, mem_image] at hx hy
    obtain ⟨j, s, hs, rfl⟩ := hx
    obtain ⟨k, t, ht, rfl⟩ := hy
    rw [hg0 j s hs, hg0 k t ht, dist_eq_norm, dist_eq_norm]
    exact hC j k d η hηpos.le hdη s hs t ht
  obtain ⟨g, hgL, hgeq⟩ := hlip.extend_pi
  have hgpt : ∀ j s, s ∈ Icc (0:ℝ) 1 → g (pt hm0 K.v j s) = pt hm0 d j s := by
    intro j s hs
    rw [← hgeq (show pt hm0 K.v j s ∈ K.set from
      mem_iUnion.2 ⟨j, pt_mem_edge hm0 K.v j hs⟩), hg0 j s hs]
  have hc1 : (⟨C * η, by positivity⟩ : NNReal) < 1 := by
    exact hCη
  have hlipt : ∀ t : ℝ, LipschitzWith ⟨C * η, by positivity⟩
      (fun x => (max 0 (min t 1)) • g x) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul]
    have h01 : ‖max 0 (min t 1)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)
    calc ‖max 0 (min t 1)‖ * ‖g x - g y‖ ≤ 1 * ‖g x - g y‖ :=
          mul_le_mul_of_nonneg_right h01 (norm_nonneg _)
      _ = dist (g x) (g y) := by rw [one_mul, dist_eq_norm]
      _ ≤ _ := hgL.dist_le_mul x y
  have hbij := fun t => homeo_of_contr _ _ hc1 (hlipt t)
  set F1 : R3 → R3 := fun x => x + g x with hF1
  have hF1eq : (fun x => x + (max 0 (min (1:ℝ) 1)) • g x) = F1 := by
    funext x; simp [hF1]
  have F1inj : Function.Injective F1 := hF1eq ▸ (hbij 1).1.1
  have hF1pt : ∀ j s, s ∈ Icc (0:ℝ) 1 → F1 (pt hm0 K.v j s) = pt hm0 w j s := by
    intro j s hs
    simp only [hF1]
    rw [hgpt j s hs, pt_add, ← hwvd]
  have hF1edge : ∀ j, F1 '' edge K.v hm0 j = edge w hm0 j := by
    intro j
    rw [edge_eq, edge_eq, image_image]
    exact image_congr (fun s hs => hF1pt j s hs)
  have hF1v : ∀ j, F1 (K.v j) = w j := by
    intro j
    rw [← pt_zero hm0 K.v j, hF1pt j 0 ⟨le_refl _, zero_le_one⟩, pt_zero]
  have winj : Function.Injective w := fun a b h => K.inj (F1inj (by rw [hF1v, hF1v, h]))
  have wsimple : ∀ i j : Fin K.m, i ≠ j → edge w hm0 i ∩ edge w hm0 j ⊆
      if next hm0 i = j then {w j} else if next hm0 j = i then {w i} else ∅ := by
    intro i j hij
    rw [← hF1edge, ← hF1edge, ← image_inter F1inj]
    refine (image_mono (f := F1) (simple' i j hij)).trans ?_
    split_ifs <;> simp [image_singleton, hF1v]
  let L : PolygonalKnot := ⟨K.m, K.hm, w, winj, wsimple⟩
  refine ⟨L, fun j i => ⟨q j i, rfl⟩, ?_⟩
  refine ⟨fun p => p.1 + (max 0 (min p.2 1)) • g p.1, ?_, fun t => (hbij t).1,
    fun t => (hbij t).2, fun x => by simp, ?_⟩
  · exact continuous_fst.add ((continuous_const.max (continuous_snd.min continuous_const)).smul
      (hgL.continuous.comp continuous_fst))
  · show (fun x => x + (max 0 (min (1:ℝ) 1)) • g x) '' K.set = L.set
    rw [hF1eq, hKset]
    show F1 '' ⋃ j, edge K.v hm0 j = ⋃ j, edge w hm0 j
    rw [image_iUnion]
    exact iUnion_congr hF1edge


lemma countable_rat :
    {L : PolygonalKnot | ∀ j i, L.v j i ∈ range (Rat.cast : ℚ → ℝ)}.Countable := by
  let e : PolygonalKnot → (Σ m : ℕ, (Fin m → Fin 3 → ℝ)) := fun K => ⟨K.m, K.v⟩
  have he : Function.Injective e := by
    intro K K' h
    obtain ⟨m, hm, v, inj, simple⟩ := K
    obtain ⟨m', hm', v', inj', simple'⟩ := K'
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    cases h2
    rfl
  let r : (Σ m : ℕ, (Fin m → Fin 3 → ℚ)) → (Σ m : ℕ, (Fin m → Fin 3 → ℝ)) :=
    fun p => ⟨p.1, fun j i => (p.2 j i : ℝ)⟩
  refine ((countable_range r).preimage he).mono ?_
  intro L hL
  simp only [mem_ofPred_eq] at hL
  choose q hq using hL
  exact ⟨⟨L.m, q⟩, by
    show (⟨L.m, fun j i => (q j i : ℝ)⟩ : Σ m : ℕ, (Fin m → Fin 3 → ℝ)) = ⟨L.m, L.v⟩
    congr 1
    funext j i
    exact hq j i⟩

end Sol_KIF_c2

open Set KnotsInsideFractals in
theorem solution : ∃ (s : Set PolygonalKnot), s.Countable ∧
    ∀ K : PolygonalKnot, ∃ L ∈ s, AmbientIsotopic K.set L.set := by
  refine ⟨_, Sol_KIF_c2.countable_rat, fun K => ?_⟩
  obtain ⟨L, hL, hiso⟩ := Sol_KIF_c2.move K
  exact ⟨L, hL, hiso⟩
