-- Prove2me | solution 1 for SimpleMenus.prop_1_pointwise_duality
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:29:13.311252+00:00
-- url     : https://prove2.me/submissions/1c70e01c-4166-4ade-a966-c9a36df60be1

import Mathlib
import Definitions.hex_f2.hex_2b.Def_SimpleMenus_pay
import Definitions.hex_37.hex_f6.Def_SimpleMenus_Assumption1
import Definitions.hex_8e.hex_e6.Def_SimpleMenus_ambiguitySet
import Definitions.hex_1a.hex_77.Def_SimpleMenus_IsPiece
import Definitions.hex_e3.hex_87.Def_SimpleMenus_ConstraintQualification
import Definitions.hex_74.hex_fb.Def_SimpleMenus_homogenizedValue
import Definitions.hex_ad.hex_78.Def_SimpleMenus_pointwiseDualValue

open MeasureTheory Set Filter Topology SimpleMenus

/-! ### Basic properties of `pay` -/

private lemma pay_nonneg_pd {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n)) (w : ℝ) :
    0 ≤ pay v x w := by
  unfold pay
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (hx.1 l) (hv_range l).1
  · exact le_refl 0

private lemma pay_le_vbar {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n)) (w : ℝ) :
    pay v x w ≤ vbar := by
  unfold pay
  calc ∑ l, (if v l ≤ w then x l * v l else 0)
      ≤ ∑ l, x l * vbar := by
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hv_range l).2 (hx.1 l)
        · exact mul_nonneg (hx.1 l) (le_trans (hv_range l).1 (hv_range l).2)
    _ = (∑ l, x l) * vbar := (Finset.sum_mul _ _ _).symm
    _ = vbar := by rw [hx.2, one_mul]

private lemma pay_measurable {n : ℕ} (v x : Fin n → ℝ) : Measurable (pay v x) := by
  unfold pay
  refine Finset.measurable_sum _ fun l _ => ?_
  exact Measurable.ite (measurableSet_Ici) measurable_const measurable_const

private lemma pay_integrable {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (H : Measure ℝ) [IsFiniteMeasure H] : Integrable (pay v x) H := by
  refine Integrable.of_bound (pay_measurable v x).aestronglyMeasurable vbar ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pay_nonneg_pd hv_range hx w)]
  exact pay_le_vbar hv_range hx w

/-! ### Finite-dimensional Farkas' Lemma via Carathéodory + Hahn-Banach -/

private lemma caratheodory_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (v : Fin m → E) (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ k ∈ S, 0 ≤ c k) :
    ∃ T ⊆ S, LinearIndependent ℝ (fun k : T => v k.1) ∧
      ∃ c' : Fin m → ℝ, (∀ k ∈ T, 0 ≤ c' k) ∧ ∑ k ∈ T, c' k • v k = ∑ k ∈ S, c k • v k := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S c with
  | h N ih =>
    by_cases hzero : ∃ k ∈ S, c k = 0
    · rcases hzero with ⟨k₀, hk₀, hck₀⟩
      have hcard_lt : (S.erase k₀).card < N := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hk₀
      have hc' : ∀ k ∈ S.erase k₀, 0 ≤ c k := fun k hk => hc k (Finset.mem_of_mem_erase hk)
      rcases ih _ hcard_lt (S.erase k₀) c hc' rfl with ⟨T, hTsub, hTli, c', hc'nn, hsum⟩
      refine ⟨T, hTsub.trans (Finset.erase_subset _ _), hTli, c', hc'nn, ?_⟩
      rw [hsum, ← Finset.add_sum_erase _ _ hk₀, hck₀, zero_smul, zero_add]
    · push_neg at hzero
      have hc_pos : ∀ k ∈ S, 0 < c k := fun k hk => lt_of_le_of_ne (hc k hk) (Ne.symm (hzero k hk))
      by_cases hli : LinearIndependent ℝ (fun k : S => v k.1)
      · exact ⟨S, Subset.rfl, hli, c, hc, rfl⟩
      · rw [Fintype.not_linearIndependent_iff] at hli
        rcases hli with ⟨d, hd_sum, ⟨k₁, hk₁_ne⟩⟩
        -- Ensure some d k > 0
        have hd_pos_ex : ∃ d' : S → ℝ, (∑ k : S, d' k • v k.1 = 0) ∧ ∃ k : S, 0 < d' k := by
          rcases lt_or_gt_of_ne hk₁_ne with hlt | hgt
          · refine ⟨fun k => -d k, ?_, k₁, neg_pos.mpr hlt⟩
            simp only [neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
            exact hd_sum
          · exact ⟨d, hd_sum, k₁, hgt⟩
        rcases hd_pos_ex with ⟨d', hd'_sum, ⟨k₂, hk₂_pos⟩⟩
        let posSet : Finset S := Finset.univ.filter (fun k => 0 < d' k)
        have hpos_ne : posSet.Nonempty := ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂_pos⟩⟩
        let ratios := posSet.image (fun k => c k.1 / d' k)
        have hrat_ne : ratios.Nonempty := hpos_ne.image _
        let t := ratios.min' hrat_ne
        have ht_mem : t ∈ ratios := Finset.min'_mem ratios hrat_ne
        rcases Finset.mem_image.mp ht_mem with ⟨k₀, hk₀_pos, ht_eq⟩
        have hk₀_dpos : 0 < d' k₀ := (Finset.mem_filter.mp hk₀_pos).2
        have ht_le : ∀ k : S, 0 < d' k → t ≤ c k.1 / d' k := fun k hk =>
          Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
        have ht_pos : 0 < t := by
          rw [← ht_eq]
          exact div_pos (hc_pos k₀.1 k₀.2) hk₀_dpos
        let c1 : Fin m → ℝ := fun k => if hk : k ∈ S then c k - t * d' ⟨k, hk⟩ else 0
        have hc1_nn : ∀ k ∈ S, 0 ≤ c1 k := by
          intro k hk
          dsimp only [c1]
          rw [dif_pos hk]
          rcases le_or_gt (d' ⟨k, hk⟩) 0 with hle | hgt
          · have h1 : t * d' ⟨k, hk⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hle
            linarith [hc k hk]
          · have h1 : t ≤ c k / d' ⟨k, hk⟩ := ht_le ⟨k, hk⟩ hgt
            have h2 : t * d' ⟨k, hk⟩ ≤ c k := (le_div_iff₀ hgt).mp h1
            linarith
        have hc1_zero : c1 k₀.1 = 0 := by
          dsimp only [c1]
          rw [dif_pos k₀.2, ← ht_eq, div_mul_cancel₀ _ (ne_of_gt hk₀_dpos), sub_self]
        have hsum_eq : ∑ k ∈ S, c1 k • v k = ∑ k ∈ S, c k • v k := by
          have h1 : ∑ k ∈ S, c1 k • v k = ∑ k : S, (c k.1 - t * d' k) • v k.1 := by
            rw [← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [c1, dif_pos k.2]
          rw [h1]
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hd'_sum,
            smul_zero, sub_zero]
          exact Finset.sum_attach S (fun k => c k • v k)
        have hcard_lt : (S.erase k₀.1).card < N := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem k₀.2
        have hc1_erase : ∀ k ∈ S.erase k₀.1, 0 ≤ c1 k := fun k hk =>
          hc1_nn k (Finset.mem_of_mem_erase hk)
        rcases ih _ hcard_lt (S.erase k₀.1) c1 hc1_erase rfl with ⟨T, hTsub, hTli, c', hc'nn, hsum⟩
        refine ⟨T, hTsub.trans (Finset.erase_subset _ _), hTli, c', hc'nn, ?_⟩
        rw [hsum, ← hsum_eq, ← Finset.add_sum_erase _ _ k₀.2, hc1_zero, zero_smul, zero_add]

private lemma isClosed_finset_cone {J : Type*} [Fintype J] {m : ℕ} (v : Fin m → (J → ℝ)) :
    IsClosed { z : J → ℝ | ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ z = ∑ k, c k • v k } := by
  classical
  let K : Set (J → ℝ) := { z | ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ z = ∑ k, c k • v k }
  let subCone (T : Finset (Fin m)) : Set (J → ℝ) :=
    { z | ∃ c : T → ℝ, (∀ k, 0 ≤ c k) ∧ z = ∑ k : T, c k • v k.1 }
  have hEq : K = ⋃ (T : Finset (Fin m))
      (_ : T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
        (fun T : Finset (Fin m) => LinearIndependent ℝ (fun k : ↥T => v k.1))), subCone T := by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, K, subCone, mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases caratheodory_cone v Finset.univ c (fun k _ => hc k) with
        ⟨T, _, hTli, c', hc'nn, hsum⟩
      refine ⟨T, hTli, fun k => c' k.1, fun k => hc'nn k.1 k.2, ?_⟩
      rw [← hsum, ← Finset.sum_attach T (fun k => c' k • v k)]
      rfl
    · rintro ⟨T, _, c, hc, rfl⟩
      refine ⟨fun k => if hk : k ∈ T then c ⟨k, hk⟩ else 0, fun k => ?_, ?_⟩
      · dsimp only
        split_ifs with hk
        · exact hc ⟨k, hk⟩
        · exact le_refl 0
      · rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [k.2]
        · intro k _ hk
          simp [hk]
  show IsClosed K
  rw [hEq]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun T hT => ?_
  have hTli : LinearIndependent ℝ (fun k : T => v k.1) := (Finset.mem_filter.mp hT).2
  let f : (T → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun c => ∑ k : T, c k • v k.1
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change ∑ k : T, c k • v k.1 = 0 at hc
    have h0 := Fintype.linearIndependent_iff.mp hTli c hc
    ext k
    exact h0 k
  rcases LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj) with ⟨L, hL⟩
  have hsub_eq : subCone T = { z | f (L z) = z } ∩ ⋂ k : T, { z | 0 ≤ L z k } := by
    ext z
    simp only [subCone, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hLc : L (f c) = c := LinearMap.congr_fun hL c
      refine ⟨?_, fun k => ?_⟩
      · change f (L (f c)) = f c
        rw [hLc]
      · change 0 ≤ L (f c) k
        rw [hLc]
        exact hc k
    · rintro ⟨hEqz, hnn⟩
      exact ⟨L z, hnn, hEqz.symm⟩
  rw [hsub_eq]
  have hf_cont : Continuous f := f.continuous_of_finiteDimensional
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  refine IsClosed.inter (isClosed_eq (hf_cont.comp hL_cont) continuous_id) ?_
  exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp hL_cont)

private lemma farkas_lemma {I J : Type*} [Fintype I] [Fintype J]
    (Φ : I → J → ℝ) (G : J → ℝ)
    (h : ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ i, 0 ≤ ∑ j, Φ i j * y j) → 0 ≤ ∑ j, G j * y j) :
    ∃ lam : I → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ j, ∑ i, lam i * Φ i j ≤ G j := by
  classical
  let eI := Fintype.equivFin I
  let eJ := Fintype.equivFin J
  let m := Fintype.card I + Fintype.card J
  let vecs : Fin m → (J → ℝ) := fun k =>
    if hk : k.1 < Fintype.card I then
      fun j => Φ (eI.symm ⟨k.1, hk⟩) j
    else
      Pi.single (eJ.symm ⟨k.1 - Fintype.card I, by omega⟩) (1 : ℝ)
  let K : Set (J → ℝ) := { z | ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ z = ∑ k, c k • vecs k }
  have hK_closed : IsClosed K := isClosed_finset_cone vecs
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨c₁, hc₁, rfl⟩ z₂ ⟨c₂, hc₂, rfl⟩ a b ha hb _
    refine ⟨fun k => a * c₁ k + b * c₂ k, fun k => add_nonneg (mul_nonneg ha (hc₁ k))
      (mul_nonneg hb (hc₂ k)), ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hG_mem : G ∈ K := by
    by_contra hnot
    rcases geometric_hahn_banach_point_closed hK_conv hK_closed hnot with ⟨f, u, hfG, hfK⟩
    have h0_mem : (0 : J → ℝ) ∈ K := ⟨0, fun _ => le_refl 0, by simp⟩
    have hu_neg : u < 0 := by simpa using hfK 0 h0_mem
    have hfG_neg : f G < 0 := lt_trans hfG hu_neg
    have hf_nonneg : ∀ z ∈ K, 0 ≤ f z := by
      intro z hz
      by_contra hneg
      push_neg at hneg
      rcases hz with ⟨c, hc, rfl⟩
      let t : ℝ := max 1 ((|u| + 1) / (-f (∑ k, c k • vecs k)))
      have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
      have htz_mem : t • (∑ k, c k • vecs k) ∈ K :=
        ⟨fun k => t * c k, fun k => mul_nonneg ht_nn (hc k), by simp [mul_smul, Finset.smul_sum]⟩
      have h1 : u < f (t • (∑ k, c k • vecs k)) := hfK _ htz_mem
      rw [map_smul, smul_eq_mul] at h1
      have hpos : 0 < -f (∑ k, c k • vecs k) := neg_pos.mpr hneg
      have h2 : (|u| + 1) / (-f (∑ k, c k • vecs k)) ≤ t := le_max_right _ _
      have h3 : |u| + 1 ≤ t * (-f (∑ k, c k • vecs k)) := (div_le_iff₀ hpos).mp h2
      have h4 : -|u| ≤ u := neg_abs_le u
      linarith
    let y : J → ℝ := fun j => f (Pi.single j (1 : ℝ))
    have hf_eq : ∀ z : J → ℝ, f z = ∑ j, z j * y j := by
      intro z
      have hz_eq : z = ∑ j, z j • Pi.single j (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have hy_nn : ∀ j, 0 ≤ y j := by
      intro j
      let idx : Fin m := ⟨Fintype.card I + (eJ j).1, by omega⟩
      have hvec : vecs idx = Pi.single j (1 : ℝ) := by
        dsimp only [vecs, idx]
        rw [dif_neg (by omega)]
        congr 1
        have hsub : Fintype.card I + (eJ j).1 - Fintype.card I = (eJ j).1 := by omega
        simp [hsub]
      have hmem : Pi.single j (1 : ℝ) ∈ K := by
        refine ⟨Pi.single idx 1, fun k => ?_, ?_⟩
        · simp [Pi.single_apply]; split_ifs <;> norm_num
        · rw [← hvec]
          simp [Pi.single_apply]
      exact hf_nonneg _ hmem
    have hPhi_nn : ∀ i, 0 ≤ ∑ j, Φ i j * y j := by
      intro i
      rw [← hf_eq (fun j => Φ i j)]
      let idx : Fin m := ⟨(eI i).1, by omega⟩
      have hvec : vecs idx = fun j => Φ i j := by
        dsimp only [vecs, idx]
        rw [dif_pos (eI i).2]
        simp
      have hmem : (fun j => Φ i j) ∈ K := by
        refine ⟨Pi.single idx 1, fun k => ?_, ?_⟩
        · simp [Pi.single_apply]; split_ifs <;> norm_num
        · rw [← hvec]
          simp [Pi.single_apply]
      exact hf_nonneg _ hmem
    have hG_nn : 0 ≤ ∑ j, G j * y j := h y hy_nn hPhi_nn
    rw [← hf_eq G] at hG_nn
    linarith
  rcases hG_mem with ⟨c, hc, hG_eq⟩
  refine ⟨fun i => c ⟨(eI i).1, by omega⟩, fun i => hc _, fun j => ?_⟩
  have hGj := congr_fun hG_eq j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hGj
  rw [hGj]
  have hsplit : ∑ k : Fin m, c k * vecs k j =
      (∑ i : I, c ⟨(eI i).1, by omega⟩ * Φ i j) +
      (∑ j' : J, c ⟨Fintype.card I + (eJ j').1, by omega⟩ * (Pi.single j' (1 : ℝ) : J → ℝ) j) := by
    rw [Fin.sum_univ_add (a := Fintype.card I) (b := Fintype.card J)]
    congr 1
    · refine Fintype.sum_equiv eI.symm _ _ fun k => ?_
      dsimp only [vecs]
      simp only [Fin.val_castAdd]
      rw [dif_pos k.2]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1; apply Fin.ext; simp
      · rfl
    · refine Fintype.sum_equiv eJ.symm _ _ fun k => ?_
      dsimp only [vecs]
      simp only [Fin.val_natAdd]
      have hnot : ¬ (Fintype.card I + k.1 < Fintype.card I) := by omega
      rw [dif_neg hnot]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1; apply Fin.ext; simp
      · congr 2; congr 1; omega
  rw [hsplit]
  have hrem_nn : 0 ≤ ∑ j' : J, c ⟨Fintype.card I + (eJ j').1, by omega⟩ *
      (Pi.single j' (1 : ℝ) : J → ℝ) j := by
    refine Finset.sum_nonneg fun j' _ => mul_nonneg (hc _) ?_
    simp [Pi.single_apply]; split_ifs <;> norm_num
  linarith

/-! ### Step-function piece helpers -/

private lemma exists_piece_of_disjoint_pd {vbar a b : ℝ} {P : Finset ℝ}
    (ha : 0 ≤ a) (hb : b ≤ vbar) (hab : a < b) (hdisj : ∀ c ∈ P, c ∉ Ioo a b) :
    ∃ a' b', a' ≤ a ∧ b ≤ b' ∧ IsPiece vbar P a' b' := by
  classical
  let S : Finset ℝ := insert 0 (insert vbar P)
  let Sle := S.filter (· ≤ a)
  let Sge := S.filter (b ≤ ·)
  have hSle : Sle.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ha⟩⟩
  have hSge : Sge.Nonempty :=
    ⟨vbar, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb⟩⟩
  refine ⟨Sle.max' hSle, Sge.min' hSge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
  · simpa [S] using (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).1
  · simpa [S] using (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).1
  · have h1 := (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).2
    have h2 := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
    linarith
  · intro c hc hcin
    have hcS : c ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
    rcases le_or_gt c a with hca | hca
    · have hle : c ≤ Sle.max' hSle := Finset.le_max' Sle c (Finset.mem_filter.mpr ⟨hcS, hca⟩)
      linarith [hcin.1]
    · rcases le_or_gt b c with hbc | hbc
      · have hge : Sge.min' hSge ≤ c := Finset.min'_le Sge c (Finset.mem_filter.mpr ⟨hcS, hbc⟩)
        linarith [hcin.2]
      · exact hdisj c hc ⟨hca, hbc⟩

/-! ### Finite-support Dirac measure helpers -/

private noncomputable def finDirac (s : Finset ℝ) (c : ℝ → ℝ) : Measure ℝ :=
  ∑ w ∈ s, ENNReal.ofReal (c w) • Measure.dirac w

private lemma finDirac_apply (s : Finset ℝ) (c : ℝ → ℝ) (A : Set ℝ) :
    finDirac s c A = ∑ w ∈ s, ENNReal.ofReal (c w) * Measure.dirac w A := by
  classical
  unfold finDirac
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, Measure.smul_apply,
        smul_eq_mul, ih]

private lemma finDirac_isFinite (s : Finset ℝ) (c : ℝ → ℝ) : IsFiniteMeasure (finDirac s c) := by
  constructor
  rw [finDirac_apply]
  refine ENNReal.sum_lt_top.mpr fun w _ => ?_
  simp [ENNReal.ofReal_lt_top]

private lemma finDirac_apply_compl {vbar : ℝ} {s : Finset ℝ} {c : ℝ → ℝ}
    (hs : ∀ w ∈ s, w ∈ Icc 0 vbar) : finDirac s c (Icc 0 vbar)ᶜ = 0 := by
  rw [finDirac_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by simp [hs w hw]), mul_zero]

private lemma finDirac_apply_Icc {p vbar : ℝ} (s : Finset ℝ) (c : ℝ → ℝ)
    (hc : ∀ w ∈ s, 0 ≤ c w) :
    finDirac s c (Icc p vbar) = ENNReal.ofReal (∑ w ∈ s, if w ∈ Icc p vbar then c w else 0) := by
  rw [finDirac_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun w hw => by split_ifs; exact hc w hw; exact le_refl 0)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Measure.dirac_apply' _ measurableSet_Icc]
  by_cases hmem : w ∈ Icc p vbar
  · simp [hmem]
  · simp [hmem]

private lemma finDirac_integrable (s : Finset ℝ) (c : ℝ → ℝ) (f : ℝ → ℝ) :
    Integrable f (finDirac s c) := by
  unfold finDirac
  refine integrable_finsetSum_measure.mpr fun w _ => ?_
  refine (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma finDirac_integral (s : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ w ∈ s, 0 ≤ c w) (f : ℝ → ℝ) :
    ∫ w, f w ∂(finDirac s c) = ∑ w ∈ s, c w * f w := by
  unfold finDirac
  rw [integral_finsetSum_measure (fun w _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hc w hw)]

private lemma ereal_le_of_forall_coe_lt_pd {a b : EReal}
    (h : ∀ r : ℝ, ((r : ℝ) : EReal) < a → ((r : ℝ) : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | top => exact le_refl ⊤
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe c =>
      have h1 := EReal.coe_le_coe_iff.mp (h (c + 1) (EReal.coe_lt_top _))
      linarith
  | coe x =>
    cases b with
    | top => exact le_top
    | bot =>
      exact absurd (h (x - 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.bot_lt_coe _))
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h1 := EReal.coe_le_coe_iff.mp (h ((x + y) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith)))
      linarith

/-! ### Main Theorem: Per-Price Strong Duality -/

theorem solution (vbar : ℝ) {K n : ℕ} (phi : Fin K → ℝ → ℝ)
    (hA : Assumption1 vbar phi) (hCQ : ConstraintQualification vbar phi) (v x : Fin n → ℝ)
    (hv_mono : Monotone v) (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (p : ℝ) (hp : p ∈ Icc 0 vbar) :
    homogenizedValue vbar phi v x p = pointwiseDualValue vbar phi v x p := by
  have hvbar : 0 ≤ vbar := le_trans hp.1 hp.2
  have hzero_le_dual : ((0 : ℝ) : EReal) ≤ pointwiseDualValue vbar phi v x p := by
    unfold pointwiseDualValue
    have hfeas0 : (∀ k : Fin K, (0 : ℝ) ≤ 0) ∧
        (∀ w ∈ Ico 0 p, ∑ k : Fin K, phi k w * 0 ≤ pay v x w) ∧
        (∀ w ∈ Icc p vbar, (0 : ℝ) + ∑ k : Fin K, phi k w * 0 ≤ pay v x w) := by
      refine ⟨fun _ => le_refl 0, fun w _ => ?_, fun w _ => ?_⟩
      · simp [pay_nonneg_pd hv_range hx w]
      · simp [pay_nonneg_pd hv_range hx w]
    exact le_iSup_of_le 0 (le_iSup_of_le (fun _ => 0) (le_iSup_of_le hfeas0 (le_refl _)))
  apply le_antisymm
  · -- Strong duality: homogenizedValue ≤ pointwiseDualValue
    classical
    refine ereal_le_of_forall_coe_lt_pd fun Vstar hVstar => ?_
    rcases lt_or_ge Vstar 0 with hVneg | hVnn
    · exact (EReal.coe_le_coe_iff.mpr (le_of_lt hVneg)).trans hzero_le_dual
    -- Split constraints into step functions and strict-Slater functions
    let K_step : Finset (Fin K) := Finset.univ.filter (fun k => IsStep vbar (phi k))
    let K_strict : Finset (Fin K) := Finset.univ.filter (fun k => ¬ IsStep vbar (phi k))
    -- Define the partial moment cone M in ℝ × ℝ × (K_strict → ℝ)
    let M : Set (ℝ × ℝ × (K_strict → ℝ)) :=
      { z | ∃ (s : Finset ℝ) (c : ℝ → ℝ) (t : ℝ) (u : K_strict → ℝ),
          (∀ w ∈ s, w ∈ Icc 0 vbar ∧ 0 ≤ c w) ∧
          (∀ k ∈ K_step, 0 ≤ ∑ w ∈ s, c w * phi k w) ∧
          0 ≤ t ∧ (∀ k, 0 ≤ u k) ∧
          z.1 = (∑ w ∈ s, c w * pay v x w) + t ∧
          z.2.1 = (∑ w ∈ s, if w ∈ Icc p vbar then c w else 0) ∧
          z.2.2 = fun k => (∑ w ∈ s, c w * phi k.1 w) - u k }
    have hM_conv : Convex ℝ M := by
      rintro z₁ ⟨s₁, c₁, t₁, u₁, hs₁, hstep₁, ht₁, hu₁, hz1₁, hz2₁, hz3₁⟩
             z₂ ⟨s₂, c₂, t₂, u₂, hs₂, hstep₂, ht₂, hu₂, hz1₂, hz2₂, hz3₂⟩ a b ha hb _
      let s := s₁ ∪ s₂
      let c : ℝ → ℝ := fun w =>
        a * (if w ∈ s₁ then c₁ w else 0) + b * (if w ∈ s₂ then c₂ w else 0)
      have hsum_comb : ∀ f : ℝ → ℝ,
          ∑ w ∈ s, c w * f w = a * (∑ w ∈ s₁, c₁ w * f w) + b * (∑ w ∈ s₂, c₂ w * f w) := by
        intro f
        have h1 : ∑ w ∈ s, c w * f w =
            a * (∑ w ∈ s, (if w ∈ s₁ then c₁ w else 0) * f w) +
            b * (∑ w ∈ s, (if w ∈ s₂ then c₂ w else 0) * f w) := by
          simp only [c, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1]
        congr 2
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun w hw => by simp [hw]
          · intro w _ hw; simp [hw]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun w hw => by simp [hw]
          · intro w _ hw; simp [hw]
      refine ⟨s, c, a * t₁ + b * t₂, fun k => a * u₁ k + b * u₂ k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_union.mp hw with h1 | h2
          · exact (hs₁ w h1).1
          · exact (hs₂ w h2).1
        · dsimp only [c]
          refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_)
          · split_ifs with h1; exact (hs₁ w h1).2; exact le_refl 0
          · split_ifs with h2; exact (hs₂ w h2).2; exact le_refl 0
      · intro k hk
        rw [hsum_comb (phi k)]
        exact add_nonneg (mul_nonneg ha (hstep₁ k hk)) (mul_nonneg hb (hstep₂ k hk))
      · exact add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
      · intro k; exact add_nonneg (mul_nonneg ha (hu₁ k)) (mul_nonneg hb (hu₂ k))
      · change a * z₁.1 + b * z₂.1 = _
        rw [hz1₁, hz1₂, hsum_comb (pay v x)]; ring
      · change a * z₁.2.1 + b * z₂.2.1 = _
        have h2 := hsum_comb (fun w => if w ∈ Icc p vbar then (1 : ℝ) else 0)
        simp only [mul_ite, mul_one, mul_zero] at h2
        rw [hz2₁, hz2₂, h2]
      · ext k
        change a * z₁.2.2 k + b * z₂.2.2 k = _
        rw [hz3₁, hz3₂, hsum_comb (phi k.1)]; ring
    -- Half 1: (Vstar, 1, 0) ∉ closure M
    let z₀ : ℝ × ℝ × (K_strict → ℝ) := (Vstar, 1, fun _ => 0)
    have hz₀_not_mem : z₀ ∉ closure M := by
      intro hmem
      -- Pick W with Vstar < W and (W : EReal) < homogenizedValue
      have hW_ex : ∃ W : ℝ, Vstar < W ∧ ((W : ℝ) : EReal) < homogenizedValue vbar phi v x p := by
        cases hH : homogenizedValue vbar phi v x p with
        | bot => rw [hH] at hVstar; exact absurd hVstar not_lt_bot
        | top => exact ⟨Vstar + 1, by linarith, EReal.coe_lt_top _⟩
        | coe h =>
          rw [hH] at hVstar
          have hVh : Vstar < h := EReal.coe_lt_coe_iff.mp hVstar
          exact ⟨(Vstar + h) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      rcases hW_ex with ⟨W, hVW, hW_lt⟩
      -- Helper to pick a point in M within ε of z₀
      have happrox : ∀ ε > 0, ∃ z ∈ M, |z.1 - Vstar| < ε ∧ |z.2.1 - 1| < ε ∧
          ∀ k : K_strict, |z.2.2 k| < ε := by
        intro ε hε
        rw [Metric.mem_closure_iff] at hmem
        rcases hmem ε hε with ⟨z, hzM, hdist⟩
        refine ⟨z, hzM, ?_, ?_, ?_⟩
        · have h1 : dist z₀.1 z.1 ≤ dist z₀ z := le_max_left _ _
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact lt_of_le_of_lt h1 hdist
        · have h1 : dist z₀.2.1 z.2.1 ≤ dist z₀.2 z.2 := le_max_left _ _
          have h2 : dist z₀.2 z.2 ≤ dist z₀ z := le_max_right _ _
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact lt_of_le_of_lt (le_trans h1 h2) hdist
        · intro k
          have h1 : dist (z₀.2.2 k) (z.2.2 k) ≤ dist z₀.2.2 z.2.2 := dist_le_pi_dist _ _ k
          have h2 : dist z₀.2.2 z.2.2 ≤ dist z₀.2 z.2 := le_max_right _ _
          have h3 : dist z₀.2 z.2 ≤ dist z₀ z := le_max_right _ _
          have h4 : |z.2.2 k| = dist (z₀.2.2 k) (z.2.2 k) := by
            simp [z₀, Real.dist_eq]
          rw [h4]
          exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hdist
      rcases hCQ with hall_step | ⟨F₀, hF₀_mem, hF₀_strict⟩
      · -- Branch 1: K_strict is empty, no F₀ needed
        have hKstrict_empty : ∀ k : Fin K, k ∉ K_strict := by
          intro k hk
          exact (Finset.mem_filter.mp hk).2 (hall_step k)
        let ε : ℝ := min (1 / 2) ((W - Vstar) / (2 * (W + 1)))
        have hW_pos : 0 < W := lt_of_le_of_lt hVnn hVW
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
        rcases happrox ε hε_pos with ⟨z, ⟨s, c, t, u, hs, hstep, ht, _, hz1, hz2, _⟩, h1, h2, _⟩
        have hmass_gt : 1 - ε < z.2.1 := by linarith [(abs_lt.mp h2).1]
        have hmass_pos : 0 < z.2.1 := by
          have : ε ≤ 1 / 2 := min_le_left _ _
          linarith
        have hpay_le : ∑ w ∈ s, c w * pay v x w ≤ Vstar + ε := by
          have := (abs_lt.mp h1).2
          linarith
        -- Rescale finDirac s c by (z.2.1)⁻¹
        let H0 := finDirac s c
        haveI : IsFiniteMeasure H0 := finDirac_isFinite s c
        let α : ENNReal := (ENNReal.ofReal z.2.1)⁻¹
        have hα_ne_top : α ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hmass_pos))
        let H : Measure ℝ := α • H0
        have hH_fin : IsFiniteMeasure H := by
          constructor
          simp only [H, Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hα_ne_top) (measure_lt_top H0 univ)
        have hH_supp : H (Icc 0 vbar)ᶜ = 0 := by
          simp only [H, H0, Measure.smul_apply, smul_eq_mul,
            finDirac_apply_compl (fun w hw => (hs w hw).1), mul_zero]
        have hH_mass : H (Icc p vbar) = 1 := by
          simp only [H, H0, Measure.smul_apply, smul_eq_mul,
            finDirac_apply_Icc s c (fun w hw => (hs w hw).2), ← hz2, α]
          exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hmass_pos)) ENNReal.ofReal_ne_top
        have hH_phi : ∀ k, Integrable (phi k) H ∧ 0 ≤ ∫ w, phi k w ∂H := by
          intro k
          have hk_step : k ∈ K_step := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_step k⟩
          refine ⟨(finDirac_integrable s c (phi k)).smul_measure hα_ne_top, ?_⟩
          rw [integral_smul_measure, finDirac_integral s c (fun w hw => (hs w hw).2)]
          exact mul_nonneg ENNReal.toReal_nonneg (hstep k hk_step)
        have hH_mem : H ∈ Hset vbar phi p := ⟨hH_fin, hH_supp, hH_mass, hH_phi⟩
        have hH_val : ∫ w, pay v x w ∂H < W := by
          rw [integral_smul_measure, finDirac_integral s c (fun w hw => (hs w hw).2)]
          have hα_toReal : α.toReal = (z.2.1)⁻¹ := by
            simp [α, ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_of_lt hmass_pos)]
          rw [hα_toReal, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hmass_pos]
          have hε_le : ε ≤ (W - Vstar) / (2 * (W + 1)) := min_le_right _ _
          have hε_bound : ε * (W + 1) ≤ (W - Vstar) / 2 := by
            have h1' : ε * (2 * (W + 1)) ≤ W - Vstar := (le_div_iff₀ (by linarith)).mp hε_le
            linarith
          nlinarith
        have hle_hom : homogenizedValue vbar phi v x p ≤ ((∫ w, pay v x w ∂H : ℝ) : EReal) :=
          iInf₂_le H hH_mem
        have hlt_hom : ((∫ w, pay v x w ∂H : ℝ) : EReal) < homogenizedValue vbar phi v x p :=
          lt_trans (EReal.coe_lt_coe_iff.mpr hH_val) hW_lt
        exact not_le_of_gt hlt_hom hle_hom
      · -- Branch 2: F₀ strictly satisfies all k ∈ K_strict
        haveI : IsProbabilityMeasure F₀ := hF₀_mem.1
        have hpayF₀_nn : 0 ≤ ∫ w, pay v x w ∂F₀ :=
          integral_nonneg (pay_nonneg_pd hv_range hx)
        have hW_pos : 0 < W := lt_of_le_of_lt hVnn hVW
        -- Pick η > 0 so that Vstar + η * (∫ pay ∂F₀) < (Vstar + W) / 2
        let η : ℝ := (W - Vstar) / (4 * ((∫ w, pay v x w ∂F₀) + 1))
        have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
        have hη_pay : η * (∫ w, pay v x w ∂F₀) ≤ (W - Vstar) / 4 := by
          have h1 : η * ((∫ w, pay v x w ∂F₀) + 1) = (W - Vstar) / 4 := by
            dsimp only [η]
            field_simp
          nlinarith
        -- Lower bound m₀ > 0 on ∫ phi k ∂F₀ over K_strict
        let m₀ : ℝ :=
          if hne : K_strict.Nonempty then
            (K_strict.image (fun k => ∫ w, phi k w ∂F₀)).min' (hne.image _)
          else 1
        have hm₀_pos : 0 < m₀ := by
          dsimp only [m₀]
          split_ifs with hne
          · rw [Finset.lt_min'_iff]
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hnotstep : ¬ IsStep vbar (phi k) := (Finset.mem_filter.mp hk).2
            exact (hF₀_strict k).resolve_left hnotstep
          · norm_num
        have hm₀_le : ∀ k ∈ K_strict, m₀ ≤ ∫ w, phi k w ∂F₀ := by
          intro k hk
          have hne : K_strict.Nonempty := ⟨k, hk⟩
          dsimp only [m₀]
          rw [dif_pos hne]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
        -- Pick ε > 0 small enough for both strict constraints and objective
        let ε : ℝ := min (min (1 / 2) (η * m₀ / 2)) ((W - Vstar) / (4 * (W + 1)))
        have hε_pos : 0 < ε :=
          lt_min (lt_min (by norm_num) (by positivity)) (div_pos (by linarith) (by linarith))
        rcases happrox ε hε_pos with ⟨z, ⟨s, c, t, u, hs, hstep, ht, hu, hz1, hz2, hz3⟩, h1, h2, h3⟩
        have hmass_gt : 1 - ε < z.2.1 := by linarith [(abs_lt.mp h2).1]
        have hmass_pos : 0 < z.2.1 := by
          have : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hpay_le : ∑ w ∈ s, c w * pay v x w ≤ Vstar + ε := by
          have := (abs_lt.mp h1).2
          linarith
        -- Construct H1 = finDirac s c + η • F₀, then normalize by H1 (Icc p vbar)
        let H0 := finDirac s c
        haveI : IsFiniteMeasure H0 := finDirac_isFinite s c
        let H1 : Measure ℝ := H0 + ENNReal.ofReal η • F₀
        haveI : IsFiniteMeasure (ENNReal.ofReal η • F₀) := by
          constructor
          simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top F₀ univ)]
        haveI : IsFiniteMeasure H1 := by
          constructor
          simp only [H1, Measure.add_apply]
          exact ENNReal.add_lt_top.mpr ⟨measure_lt_top H0 univ, measure_lt_top _ univ⟩
        set Mmass : ENNReal := H1 (Icc p vbar) with hMmass_def
        have hMmass_eq : Mmass = ENNReal.ofReal z.2.1 + ENNReal.ofReal η * F₀ (Icc p vbar) := by
          simp only [hMmass_def, H1, H0, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
            finDirac_apply_Icc s c (fun w hw => (hs w hw).2), ← hz2]
        have hMmass_ge : ENNReal.ofReal z.2.1 ≤ Mmass := by
          rw [hMmass_eq]; exact le_self_add
        have hMmass_pos : 0 < Mmass :=
          lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hmass_pos) hMmass_ge
        have hMmass_ne_top : Mmass ≠ ⊤ := measure_ne_top H1 (Icc p vbar)
        have hMmass_toReal_ge : z.2.1 ≤ Mmass.toReal := by
          rw [← ENNReal.toReal_ofReal (le_of_lt hmass_pos)]
          exact ENNReal.toReal_mono hMmass_ne_top hMmass_ge
        have hMmass_toReal_pos : 0 < Mmass.toReal := lt_of_lt_of_le hmass_pos hMmass_toReal_ge
        let α : ENNReal := Mmass⁻¹
        have hα_ne_top : α ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt hMmass_pos)
        let H : Measure ℝ := α • H1
        have hH_fin : IsFiniteMeasure H := by
          constructor
          simp only [H, Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hα_ne_top) (measure_lt_top H1 univ)
        have hH_supp : H (Icc 0 vbar)ᶜ = 0 := by
          simp only [H, H1, H0, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
            finDirac_apply_compl (fun w hw => (hs w hw).1), hF₀_mem.2.1, mul_zero, add_zero]
        have hH_mass : H (Icc p vbar) = 1 := by
          simp only [H, Measure.smul_apply, smul_eq_mul, ← hMmass_def, α]
          exact ENNReal.inv_mul_cancel (ne_of_gt hMmass_pos) hMmass_ne_top
        have hH_phi : ∀ k, Integrable (phi k) H ∧ 0 ≤ ∫ w, phi k w ∂H := by
          intro k
          have hint0 : Integrable (phi k) H0 := finDirac_integrable s c (phi k)
          have hintF : Integrable (phi k) (ENNReal.ofReal η • F₀) :=
            (hF₀_mem.2.2 k).1.smul_measure ENNReal.ofReal_ne_top
          have hint1 : Integrable (phi k) H1 := integrable_add_measure.mpr ⟨hint0, hintF⟩
          refine ⟨hint1.smul_measure hα_ne_top, ?_⟩
          rw [integral_smul_measure, integral_add_measure hint0 hintF,
              finDirac_integral s c (fun w hw => (hs w hw).2), integral_smul_measure,
              ENNReal.toReal_ofReal (le_of_lt hη_pos)]
          simp only [smul_eq_mul]
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          by_cases hk : IsStep vbar (phi k)
          · have hk_step : k ∈ K_step := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
            exact add_nonneg (hstep k hk_step) (mul_nonneg (le_of_lt hη_pos) (hF₀_mem.2.2 k).2)
          · have hk_strict : k ∈ K_strict := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
            have h3k := (abs_lt.mp (h3 ⟨k, hk_strict⟩)).1
            have hz3k : z.2.2 ⟨k, hk_strict⟩ = (∑ w ∈ s, c w * phi k w) - u ⟨k, hk_strict⟩ :=
              congr_fun hz3 ⟨k, hk_strict⟩
            have hsum_ge : -ε ≤ ∑ w ∈ s, c w * phi k w := by
              have huk := hu ⟨k, hk_strict⟩
              linarith
            have hF_ge : m₀ ≤ ∫ w, phi k w ∂F₀ := hm₀_le k hk_strict
            have hε_le : ε ≤ η * m₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
            nlinarith
        have hH_mem : H ∈ Hset vbar phi p := ⟨hH_fin, hH_supp, hH_mass, hH_phi⟩
        have hH_val : ∫ w, pay v x w ∂H < W := by
          have hint0 : Integrable (pay v x) H0 := finDirac_integrable s c (pay v x)
          have hintF : Integrable (pay v x) (ENNReal.ofReal η • F₀) :=
            (pay_integrable hv_range hx F₀).smul_measure ENNReal.ofReal_ne_top
          rw [integral_smul_measure, integral_add_measure hint0 hintF,
              finDirac_integral s c (fun w hw => (hs w hw).2), integral_smul_measure,
              smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt hη_pos)]
          have hα_toReal : α.toReal = Mmass.toReal⁻¹ := ENNReal.toReal_inv _
          rw [hα_toReal, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hMmass_toReal_pos]
          have hε_le : ε ≤ (W - Vstar) / (4 * (W + 1)) := min_le_right _ _
          have hε_bound : ε * (W + 1) ≤ (W - Vstar) / 4 := by
            have h1' : ε * (4 * (W + 1)) ≤ W - Vstar := (le_div_iff₀ (by linarith)).mp hε_le
            linarith
          nlinarith
        have hle_hom : homogenizedValue vbar phi v x p ≤ ((∫ w, pay v x w ∂H : ℝ) : EReal) :=
          iInf₂_le H hH_mem
        have hlt_hom : ((∫ w, pay v x w ∂H : ℝ) : EReal) < homogenizedValue vbar phi v x p :=
          lt_trans (EReal.coe_lt_coe_iff.mpr hH_val) hW_lt
        exact not_le_of_gt hlt_hom hle_hom
    -- Half 2: Separate z₀ from closure M via Hahn-Banach
    have hM_cl_conv : Convex ℝ (closure M) := hM_conv.closure
    rcases geometric_hahn_banach_point_closed hM_cl_conv isClosed_closure hz₀_not_mem with
      ⟨f, thresh, hfz₀, hfM⟩
    have h0_mem : (0 : ℝ × ℝ × (K_strict → ℝ)) ∈ M :=
      ⟨∅, fun _ => 0, 0, fun _ => 0, by simp, by simp, le_refl 0, fun _ => le_refl 0,
       by simp, by simp, by ext k; simp⟩
    have hthresh_neg : thresh < 0 := by simpa using hfM 0 (subset_closure h0_mem)
    have hfz₀_neg : f z₀ < 0 := lt_trans hfz₀ hthresh_neg
    have hM_scale : ∀ (r : ℝ), 0 ≤ r → ∀ z ∈ M, r • z ∈ M := by
      rintro r hr z ⟨s, c, t, u, hs, hstep, ht, hu, hz1, hz2, hz3⟩
      refine ⟨s, fun w => r * c w, r * t, fun k => r * u k,
        fun w hw => ⟨(hs w hw).1, mul_nonneg hr (hs w hw).2⟩,
        fun k hk => ?_, mul_nonneg hr ht, fun k => mul_nonneg hr (hu k), ?_, ?_, ?_⟩
      · simp only [mul_assoc, ← Finset.mul_sum]
        exact mul_nonneg hr (hstep k hk)
      · change r * z.1 = _
        rw [hz1]; simp only [mul_assoc, ← Finset.mul_sum]; ring
      · change r * z.2.1 = _
        rw [hz2]
        have h1 : ∑ w ∈ s, (if w ∈ Icc p vbar then r * c w else 0) =
            r * ∑ w ∈ s, (if w ∈ Icc p vbar then c w else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
        exact h1.symm
      · ext k
        change r * z.2.2 k = _
        rw [hz3]; simp only [mul_assoc, ← Finset.mul_sum]; ring
    have hf_nonneg : ∀ z ∈ M, 0 ≤ f z := by
      intro z hz
      by_contra hneg
      push_neg at hneg
      let t : ℝ := max 1 ((|thresh| + 1) / (-f z))
      have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
      have h1 : thresh < f (t • z) := hfM _ (subset_closure (hM_scale t ht_nn z hz))
      rw [map_smul, smul_eq_mul] at h1
      have hpos : 0 < -f z := neg_pos.mpr hneg
      have h2 : |thresh| + 1 ≤ t * (-f z) := (div_le_iff₀ hpos).mp (le_max_right _ _)
      have h3 : -|thresh| ≤ thresh := neg_abs_le thresh
      linarith
    -- Decompose f into (a, b, -lam_strict)
    let a : ℝ := f (1, 0, 0)
    let b : ℝ := f (0, 1, 0)
    let lam_strict : K_strict → ℝ := fun k => -f (0, 0, Pi.single k (1 : ℝ))
    have hf_decomp : ∀ (α β : ℝ) (γ : K_strict → ℝ),
        f (α, β, γ) = a * α + b * β - ∑ k : K_strict, lam_strict k * γ k := by
      intro α β γ
      have hvec : (α, β, γ) = α • ((1 : ℝ), (0 : ℝ), (0 : K_strict → ℝ)) +
          β • ((0 : ℝ), (1 : ℝ), (0 : K_strict → ℝ)) +
          ∑ k : K_strict, γ k • ((0 : ℝ), (0 : ℝ), Pi.single k (1 : ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, Prod.fst_sum]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      simp only [map_add, map_smul, map_sum, smul_eq_mul, a, b, lam_strict]
      simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have ha_nn : 0 ≤ a := by
      have hmem : ((1 : ℝ), (0 : ℝ), (0 : K_strict → ℝ)) ∈ M :=
        ⟨∅, fun _ => 0, 1, fun _ => 0, by simp, by simp, zero_le_one, fun _ => le_refl 0,
         by simp, by simp, by ext k; simp⟩
      exact hf_nonneg _ hmem
    have hlam_strict_nn : ∀ k : K_strict, 0 ≤ lam_strict k := by
      intro k
      have hmem : ((0 : ℝ), (0 : ℝ), -Pi.single k (1 : ℝ)) ∈ M :=
        ⟨∅, fun _ => 0, 0, Pi.single k 1, by simp, by simp, le_refl 0,
         fun k' => by simp [Pi.single_apply]; split_ifs <;> norm_num,
         by simp, by simp, by ext k'; simp⟩
      have h1 := hf_nonneg _ hmem
      have h2 : f ((0 : ℝ), (0 : ℝ), -Pi.single k (1 : ℝ)) = -f (0, 0, Pi.single k (1 : ℝ)) := by
        rw [← map_neg]; congr 1; ext <;> simp
      rw [h2] at h1
      exact h1
    have hfz₀_lt : a * Vstar + b < 0 := by
      have h1 := hf_decomp Vstar 1 (fun _ => 0)
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at h1
      linarith
    -- Define g(w) and prove: for all (s, c) satisfying K_step constraints, ∑ c w * g w ≥ 0
    let g : ℝ → ℝ := fun w =>
      a * pay v x w + b * (if w ∈ Icc p vbar then (1 : ℝ) else 0) -
        ∑ k : K_strict, lam_strict k * phi k.1 w
    have hg_nonneg : ∀ (s : Finset ℝ) (c : ℝ → ℝ),
        (∀ w ∈ s, w ∈ Icc 0 vbar ∧ 0 ≤ c w) →
        (∀ k ∈ K_step, 0 ≤ ∑ w ∈ s, c w * phi k w) →
        0 ≤ ∑ w ∈ s, c w * g w := by
      intro s c hs hstep
      let z : ℝ × ℝ × (K_strict → ℝ) :=
        (∑ w ∈ s, c w * pay v x w,
         ∑ w ∈ s, if w ∈ Icc p vbar then c w else 0,
         fun k => ∑ w ∈ s, c w * phi k.1 w)
      have hz_mem : z ∈ M :=
        ⟨s, c, 0, fun _ => 0, hs, hstep, le_refl 0, fun _ => le_refl 0,
         by simp [z], by simp [z], by ext k; simp [z]⟩
      have hfz := hf_nonneg z hz_mem
      rw [hf_decomp] at hfz
      have hEq : ∑ w ∈ s, c w * g w =
          a * (∑ w ∈ s, c w * pay v x w) +
          b * (∑ w ∈ s, if w ∈ Icc p vbar then c w else 0) -
          ∑ k : K_strict, lam_strict k * (∑ w ∈ s, c w * phi k.1 w) := by
        simp only [g, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun w _ => by ring
      rw [hEq]
      exact hfz
    -- Build finite partition J of Icc 0 vbar on which every phi k (k ∈ K_step) is constant
    have hstep_P : ∀ k : K_step, ∃ P : Finset ℝ, (P : Set ℝ) ⊆ Icc 0 vbar ∧
        ∀ a' b', IsPiece vbar P a' b' → ∃ val : ℝ, ∀ w ∈ Ioo a' b', phi k.1 w = val :=
      fun k => (Finset.mem_filter.mp k.2).2
    let P_all : Finset ℝ :=
      insert 0 (insert vbar (Finset.univ.biUnion (fun k : K_step => (hstep_P k).choose)))
    have hP_all_sub : (P_all : Set ℝ) ⊆ Icc 0 vbar := by
      intro w hw
      simp only [P_all, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, mem_insert_iff,
        mem_iUnion, exists_prop] at hw
      rcases hw with h0 | hv | ⟨k, _, hk⟩
      · rw [h0]; exact ⟨le_refl 0, hvbar⟩
      · rw [hv]; exact ⟨hvbar, le_refl vbar⟩
      · exact (hstep_P k).choose_spec.1 hk
    let OpenIdx := { ab : P_all × P_all // ab.1.1 < ab.2.1 ∧ ∀ c ∈ P_all, c ∉ Ioo ab.1.1 ab.2.1 }
    let J := P_all ⊕ OpenIdx
    let pieceSet : J → Set ℝ := fun j =>
      match j with
      | Sum.inl pt => {pt.1}
      | Sum.inr ab => Ioo ab.1.1.1 ab.1.2.1
    have hpiece_ne : ∀ j : J, (pieceSet j).Nonempty := by
      intro j
      cases j with
      | inl pt => exact ⟨pt.1, mem_singleton _⟩
      | inr ab => exact ⟨(ab.1.1.1 + ab.1.2.1) / 2, ⟨by linarith [ab.2.1], by linarith [ab.2.1]⟩⟩
    have hpiece_sub : ∀ j : J, pieceSet j ⊆ Icc 0 vbar := by
      intro j w hw
      cases j with
      | inl pt => rw [mem_singleton_iff.mp hw]; exact hP_all_sub pt.2
      | inr ab =>
        have h1 := hP_all_sub ab.1.1.2
        have h2 := hP_all_sub ab.1.2.2
        exact ⟨le_trans h1.1 (le_of_lt hw.1), le_trans (le_of_lt hw.2) h2.2⟩
    have hpiece_cover : ∀ w ∈ Icc 0 vbar, ∃ j : J, w ∈ pieceSet j := by
      intro w hw
      by_cases hwP : w ∈ P_all
      · exact ⟨Sum.inl ⟨w, hwP⟩, mem_singleton w⟩
      · have h0P : (0 : ℝ) ∈ P_all := Finset.mem_insert_self _ _
        have hvP : vbar ∈ P_all := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hw_pos : 0 < w := lt_of_le_of_ne hw.1 (fun h => hwP (h ▸ h0P))
        have hw_lt : w < vbar := lt_of_le_of_ne hw.2 (fun h => hwP (h.symm ▸ hvP))
        let P_lt := P_all.filter (· < w)
        let P_gt := P_all.filter (w < ·)
        have hPlt_ne : P_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0P, hw_pos⟩⟩
        have hPgt_ne : P_gt.Nonempty := ⟨vbar, Finset.mem_filter.mpr ⟨hvP, hw_lt⟩⟩
        let a' := P_lt.max' hPlt_ne
        let b' := P_gt.min' hPgt_ne
        have ha'_mem : a' ∈ P_all := (Finset.mem_filter.mp (Finset.max'_mem P_lt hPlt_ne)).1
        have ha'_lt : a' < w := (Finset.mem_filter.mp (Finset.max'_mem P_lt hPlt_ne)).2
        have hb'_mem : b' ∈ P_all := (Finset.mem_filter.mp (Finset.min'_mem P_gt hPgt_ne)).1
        have hw_lt_b' : w < b' := (Finset.mem_filter.mp (Finset.min'_mem P_gt hPgt_ne)).2
        have hnoP : ∀ c ∈ P_all, c ∉ Ioo a' b' := by
          intro c hc hcin
          rcases lt_trichotomy c w with hlt | rfl | hgt
          · have hle : c ≤ a' := Finset.le_max' P_lt c (Finset.mem_filter.mpr ⟨hc, hlt⟩)
            linarith [hcin.1]
          · exact hwP hc
          · have hge : b' ≤ c := Finset.min'_le P_gt c (Finset.mem_filter.mpr ⟨hc, hgt⟩)
            linarith [hcin.2]
        exact ⟨Sum.inr ⟨(⟨a', ha'_mem⟩, ⟨b', hb'_mem⟩), lt_trans ha'_lt hw_lt_b', hnoP⟩,
          ⟨ha'_lt, hw_lt_b'⟩⟩
    -- Every phi k (k ∈ K_step) is constant on each pieceSet j
    have hphi_const : ∀ (k : K_step) (j : J),
        ∃ val : ℝ, ∀ w ∈ pieceSet j, phi k.1 w = val := by
      intro k j
      cases j with
      | inl pt => exact ⟨phi k.1 pt.1, fun w hw => by rw [mem_singleton_iff.mp hw]⟩
      | inr ab =>
        have hdisj : ∀ c ∈ (hstep_P k).choose, c ∉ Ioo ab.1.1.1 ab.1.2.1 := by
          intro c hc
          apply ab.2.2 c
          simp only [P_all, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨k, hc⟩)
        have ha_nn' : 0 ≤ ab.1.1.1 := (hP_all_sub ab.1.1.2).1
        have hb_le' : ab.1.2.1 ≤ vbar := (hP_all_sub ab.1.2.2).2
        rcases exists_piece_of_disjoint_pd ha_nn' hb_le' ab.2.1 hdisj with
          ⟨a', b', ha', hb', hpiece⟩
        rcases (hstep_P k).choose_spec.2 a' b' hpiece with ⟨val, hval⟩
        exact ⟨val, fun w hw => hval w ⟨lt_of_le_of_lt ha' hw.1, lt_of_lt_of_le hw.2 hb'⟩⟩
    -- g is bounded below on Icc 0 vbar
    have hg_bddBelow : ∃ B_lo : ℝ, ∀ w ∈ Icc 0 vbar, B_lo ≤ g w := by
      have hphi_C : ∀ k : Fin K, ∃ C : ℝ, ∀ w ∈ Icc 0 vbar, |phi k w| ≤ C := fun k => (hA k).1
      refine ⟨-|b| - ∑ k : K_strict, lam_strict k * (hphi_C k.1).choose, fun w hw => ?_⟩
      dsimp only [g]
      have h1 : 0 ≤ a * pay v x w := mul_nonneg ha_nn (pay_nonneg_pd hv_range hx w)
      have h2 : -|b| ≤ b * (if w ∈ Icc p vbar then (1 : ℝ) else 0) := by
        split_ifs
        · rw [mul_one]; exact neg_abs_le b
        · rw [mul_zero]; linarith [abs_nonneg b]
      have h3 : ∑ k : K_strict, lam_strict k * phi k.1 w ≤
          ∑ k : K_strict, lam_strict k * (hphi_C k.1).choose := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (abs_le.mp ((hphi_C k.1).choose_spec w hw)).2 (hlam_strict_nn k)
      linarith
    rcases hg_bddBelow with ⟨B_lo, hB_lo⟩
    -- Matrix Φ and vector G for Farkas' lemma
    let Φ : K_step → J → ℝ := fun k j => (hphi_const k j).choose
    let G : J → ℝ := fun j => sInf (g '' pieceSet j)
    have hG_bdd : ∀ j : J, BddBelow (g '' pieceSet j) := fun j =>
      ⟨B_lo, by rintro _ ⟨w, hw, rfl⟩; exact hB_lo w (hpiece_sub j hw)⟩
    have hG_le : ∀ (j : J) (w : ℝ), w ∈ pieceSet j → G j ≤ g w := fun j w hw =>
      csInf_le (hG_bdd j) ⟨w, hw, rfl⟩
    -- Verify Farkas' lemma hypothesis
    have hfarkas_hyp : ∀ y : J → ℝ, (∀ j, 0 ≤ y j) →
        (∀ k : K_step, 0 ≤ ∑ j : J, Φ k j * y j) → 0 ≤ ∑ j : J, G j * y j := by
      intro y hy_nn hy_phi
      by_contra hneg
      push_neg at hneg
      have hsum_y_pos : 0 < ∑ j : J, y j := by
        by_contra hle
        push_neg at hle
        have hy0 : ∀ j : J, y j = 0 := fun j =>
          le_antisymm (by
            have h1 : y j ≤ ∑ j' : J, y j' :=
              Finset.single_le_sum (fun j' _ => hy_nn j') (Finset.mem_univ j)
            linarith) (hy_nn j)
        have : ∑ j : J, G j * y j = 0 := Finset.sum_eq_zero fun j _ => by rw [hy0 j, mul_zero]
        linarith
      let δ : ℝ := (-(∑ j : J, G j * y j)) / (2 * ∑ j : J, y j)
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hneg) (by positivity)
      have hpick : ∀ j : J, ∃ w ∈ pieceSet j, g w < G j + δ := by
        intro j
        rcases Real.lt_sInf_add_pos ((hpiece_ne j).image g) hδ_pos with ⟨_, ⟨w, hw, rfl⟩, hlt⟩
        exact ⟨w, hw, hlt⟩
      let w_of : J → ℝ := fun j => (hpick j).choose
      let s : Finset ℝ := Finset.univ.image w_of
      let c : ℝ → ℝ := fun w => ∑ j ∈ Finset.univ.filter (fun j => w_of j = w), y j
      have hsum_push : ∀ f : ℝ → ℝ, ∑ w ∈ s, c w * f w = ∑ j : J, y j * f (w_of j) := by
        intro f
        calc ∑ w ∈ s, c w * f w
            = ∑ w ∈ s, ∑ j ∈ Finset.univ.filter (fun j => w_of j = w), y j * f w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
          _ = ∑ w ∈ s, ∑ j ∈ Finset.univ.filter (fun j => w_of j = w), y j * f (w_of j) := by
              refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j hj => ?_
              rw [(Finset.mem_filter.mp hj).2]
          _ = ∑ j : J, y j * f (w_of j) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := w_of)
                (fun j _ => Finset.mem_image_of_mem w_of (Finset.mem_univ j))]
      have hs_ok : ∀ w ∈ s, w ∈ Icc 0 vbar ∧ 0 ≤ c w := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact ⟨hpiece_sub j (hpick j).choose_spec.1,
               Finset.sum_nonneg fun j' _ => hy_nn j'⟩
      have hstep_ok : ∀ k ∈ K_step, 0 ≤ ∑ w ∈ s, c w * phi k w := by
        intro k hk
        rw [hsum_push (phi k)]
        have hEq : ∑ j : J, y j * phi k (w_of j) = ∑ j : J, Φ ⟨k, hk⟩ j * y j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hphi_const ⟨k, hk⟩ j).choose_spec (w_of j) (hpick j).choose_spec.1, mul_comm]
        rw [hEq]
        exact hy_phi ⟨k, hk⟩
      have h0_le : 0 ≤ ∑ w ∈ s, c w * g w := hg_nonneg s c hs_ok hstep_ok
      rw [hsum_push g] at h0_le
      have hlt_sum : ∑ j : J, y j * g (w_of j) ≤ ∑ j : J, y j * (G j + δ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_of_lt (hpick j).choose_spec.2) (hy_nn j)
      have hcalc : ∑ j : J, y j * (G j + δ) = (∑ j : J, G j * y j) + δ * (∑ j : J, y j) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · rw [mul_comm]
      have hδ_mul : δ * (∑ j : J, y j) = (-(∑ j : J, G j * y j)) / 2 := by
        dsimp only [δ]
        field_simp
      linarith
    -- Apply Farkas' lemma to get lam_step : K_step → ℝ
    rcases farkas_lemma Φ G hfarkas_hyp with ⟨lam_step, hlam_step_nn, hlam_step_le⟩
    -- Combine lam_step and lam_strict into lam_all : Fin K → ℝ
    let lam_all : Fin K → ℝ := fun k =>
      if hk : k ∈ K_step then lam_step ⟨k, hk⟩
      else lam_strict ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩
    have hlam_all_nn : ∀ k : Fin K, 0 ≤ lam_all k := by
      intro k
      dsimp only [lam_all]
      split_ifs with hk
      · exact hlam_step_nn ⟨k, hk⟩
      · exact hlam_strict_nn _
    have hsum_split : ∀ w : ℝ,
        ∑ k : Fin K, phi k w * lam_all k =
          (∑ k : K_step, lam_step k * phi k.1 w) + (∑ k : K_strict, lam_strict k * phi k.1 w) := by
      intro w
      have hdisj : Disjoint K_step K_strict := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : K_step ∪ K_strict = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, K_step,
          K_strict]
        exact em _
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · rw [← Finset.sum_attach K_step]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [lam_all]
        rw [dif_pos k.2, mul_comm]
      · rw [← Finset.sum_attach K_strict]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : k.1 ∉ K_step := fun h => (Finset.mem_filter.mp k.2).2 (Finset.mem_filter.mp h).2
        dsimp only [lam_all]
        rw [dif_neg hnot, mul_comm]
    -- Key pointwise inequality for ALL w ∈ Icc 0 vbar
    have hpt : ∀ w ∈ Icc 0 vbar,
        ∑ k : Fin K, phi k w * lam_all k ≤
          a * pay v x w + b * (if w ∈ Icc p vbar then (1 : ℝ) else 0) := by
      intro w hw
      rcases hpiece_cover w hw with ⟨j, hwj⟩
      rw [hsum_split w]
      have hstep_sum_eq : ∑ k : K_step, lam_step k * phi k.1 w =
          ∑ k : K_step, lam_step k * Φ k j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hphi_const k j).choose_spec w hwj]
      have h1 : ∑ k : K_step, lam_step k * phi k.1 w ≤ g w := by
        rw [hstep_sum_eq]
        exact (hlam_step_le j).trans (hG_le j w hwj)
      dsimp only [g] at h1
      linarith
    -- Finish by splitting on a > 0 vs a = 0
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · -- a = 0: b < 0, dual is unbounded (+∞)!
      have hb_neg : b < 0 := by
        rw [← ha0, zero_mul, zero_add] at hfz₀_lt
        exact hfz₀_lt
      let M_scale : ℝ := (Vstar + 1) / (-b)
      have hM_pos : 0 < M_scale := div_pos (by linarith) (neg_pos.mpr hb_neg)
      let lam0 : ℝ := M_scale * (-b)
      let lam : Fin K → ℝ := fun k => M_scale * lam_all k
      have hdual_feas : (∀ k, 0 ≤ lam k) ∧
          (∀ w ∈ Ico 0 p, ∑ k, phi k w * lam k ≤ pay v x w) ∧
          (∀ w ∈ Icc p vbar, lam0 + ∑ k, phi k w * lam k ≤ pay v x w) := by
        refine ⟨fun k => mul_nonneg (le_of_lt hM_pos) (hlam_all_nn k), fun w hw => ?_, fun w hw => ?_⟩
        · have hw_Icc : w ∈ Icc 0 vbar := ⟨hw.1, le_trans (le_of_lt hw.2) hp.2⟩
          have h1 := hpt w hw_Icc
          have hnot : w ∉ Icc p vbar := fun h => not_lt_of_ge h.1 hw.2
          rw [if_neg hnot, ← ha0, zero_mul, mul_zero, add_zero] at h1
          have h2 : ∑ k, phi k w * lam k = M_scale * ∑ k, phi k w * lam_all k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [lam]; ring
          rw [h2]
          exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hM_pos) h1).trans
            (pay_nonneg_pd hv_range hx w)
        · have hw_Icc : w ∈ Icc 0 vbar := ⟨le_trans hp.1 hw.1, hw.2⟩
          have h1 := hpt w hw_Icc
          rw [if_pos hw, ← ha0, zero_mul, mul_one, zero_add] at h1
          have h2 : ∑ k, phi k w * lam k = M_scale * ∑ k, phi k w * lam_all k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [lam]; ring
          rw [h2]
          have h3 : lam0 + M_scale * ∑ k, phi k w * lam_all k ≤ 0 := by
            dsimp only [lam0]
            have : M_scale * (-b) + M_scale * ∑ k, phi k w * lam_all k =
                M_scale * (∑ k, phi k w * lam_all k - b) := by ring
            rw [this]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hM_pos) (by linarith)
          exact h3.trans (pay_nonneg_pd hv_range hx w)
      have hlam0_ge : Vstar ≤ lam0 := by
        dsimp only [lam0, M_scale]
        rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hb_neg))]
        linarith
      unfold pointwiseDualValue
      exact (EReal.coe_le_coe_iff.mpr hlam0_ge).trans
        (le_iSup_of_le lam0 (le_iSup_of_le lam (le_iSup_of_le hdual_feas (le_refl _))))
    · -- a > 0: divide by a!
      let lam0 : ℝ := -b / a
      let lam : Fin K → ℝ := fun k => lam_all k / a
      have hdual_feas : (∀ k, 0 ≤ lam k) ∧
          (∀ w ∈ Ico 0 p, ∑ k, phi k w * lam k ≤ pay v x w) ∧
          (∀ w ∈ Icc p vbar, lam0 + ∑ k, phi k w * lam k ≤ pay v x w) := by
        refine ⟨fun k => div_nonneg (hlam_all_nn k) (le_of_lt ha_pos), fun w hw => ?_, fun w hw => ?_⟩
        · have hw_Icc : w ∈ Icc 0 vbar := ⟨hw.1, le_trans (le_of_lt hw.2) hp.2⟩
          have h1 := hpt w hw_Icc
          have hnot : w ∉ Icc p vbar := fun h => not_lt_of_ge h.1 hw.2
          rw [if_neg hnot, mul_zero, add_zero] at h1
          have h2 : ∑ k, phi k w * lam k = (∑ k, phi k w * lam_all k) / a := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by dsimp only [lam]; ring
          rw [h2, div_le_iff₀ ha_pos]
          linarith
        · have hw_Icc : w ∈ Icc 0 vbar := ⟨le_trans hp.1 hw.1, hw.2⟩
          have h1 := hpt w hw_Icc
          rw [if_pos hw, mul_one] at h1
          have h2 : ∑ k, phi k w * lam k = (∑ k, phi k w * lam_all k) / a := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by dsimp only [lam]; ring
          rw [h2]
          have h3 : lam0 + (∑ k, phi k w * lam_all k) / a =
              (-b + ∑ k, phi k w * lam_all k) / a := by
            dsimp only [lam0]; ring
          rw [h3, div_le_iff₀ ha_pos]
          linarith
      have hlam0_ge : Vstar ≤ lam0 := by
        dsimp only [lam0]
        rw [le_div_iff₀ ha_pos]
        linarith
      unfold pointwiseDualValue
      exact (EReal.coe_le_coe_iff.mpr hlam0_ge).trans
        (le_iSup_of_le lam0 (le_iSup_of_le lam (le_iSup_of_le hdual_feas (le_refl _))))
  · -- Weak duality: pointwiseDualValue ≤ homogenizedValue
    unfold pointwiseDualValue homogenizedValue
    refine iSup_le fun lam0 => iSup_le fun lam => iSup_le fun hdual => le_iInf₂ fun H hH => ?_
    rcases hdual with ⟨hlam_nn, hlo, hhi⟩
    rcases hH with ⟨hfin, hsupp, hmass, hphi⟩
    rw [EReal.coe_le_coe_iff]
    let ind : ℝ → ℝ := (Icc p vbar).indicator (fun _ => lam0)
    let lhs : ℝ → ℝ := fun w => ind w + ∑ k, phi k w * lam k
    have hind_int : Integrable ind H := (integrable_const lam0).indicator measurableSet_Icc
    have hsum_int : Integrable (fun w => ∑ k, phi k w * lam k) H :=
      integrable_finset_sum _ fun k _ => (hphi k).1.mul_const (lam k)
    have hlhs_int : Integrable lhs H := hind_int.add hsum_int
    have hpay_int : Integrable (pay v x) H := pay_integrable hv_range hx H
    have hae : ∀ᵐ w ∂H, lhs w ≤ pay v x w := by
      have hmem_ae : ∀ᵐ w ∂H, w ∈ Icc 0 vbar := by
        rw [ae_iff]
        exact hsupp
      filter_upwards [hmem_ae] with w hw
      dsimp only [lhs, ind]
      by_cases hwp : w ∈ Icc p vbar
      · rw [indicator_of_mem hwp]
        exact hhi w hwp
      · rw [indicator_of_notMem hwp, zero_add]
        have hlt : w < p := by
          by_contra hge
          push_neg at hge
          exact hwp ⟨hge, hw.2⟩
        exact hlo w ⟨hw.1, hlt⟩
    have hint_le : ∫ w, lhs w ∂H ≤ ∫ w, pay v x w ∂H := integral_mono_ae hlhs_int hpay_int hae
    have hlhs_eq : ∫ w, lhs w ∂H = lam0 + ∑ k, (∫ w, phi k w ∂H) * lam k := by
      dsimp only [lhs]
      rw [integral_add hind_int hsum_int]
      congr 1
      · dsimp only [ind]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real_def, hmass, ENNReal.toReal_one, one_mul]
      · rw [integral_finset_sum _ fun k _ => (hphi k).1.mul_const (lam k)]
        refine Finset.sum_congr rfl fun k _ => integral_mul_const _ _
    have hsum_nn : 0 ≤ ∑ k, (∫ w, phi k w ∂H) * lam k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hphi k).2 (hlam_nn k)
    linarith
