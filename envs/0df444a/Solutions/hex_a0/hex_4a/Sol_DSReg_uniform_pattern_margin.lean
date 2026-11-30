-- Prove2me | solution 1 for DSReg.uniform_pattern_margin
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:18:26.892703+00:00
-- url     : https://prove2.me/submissions/37a8c6b7-1e7a-4d8c-9126-30a1bffe954d

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → Fin p → ℝ) (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z)
    (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (hsd : StructuralDiversity (footprint μ (depJac g)))
    (hfnc : FunctionalNoCancellation μ (depJac g)) (hd : 2 ≤ d)
    (δ : ℝ) (hδ : 0 < δ) (hK : ∃ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, δ ≤ distSP U) :
    0 < rhoStar μ (depJac g) δ := by
  classical
  let O : Set (Matrix (Fin d) (Fin d) ℝ) := Matrix.orthogonalGroup (Fin d) ℝ
  let K := {U ∈ O | δ ≤ distSP U}
  have box : O ⊆ (Set.Icc (-1 : ℝ) 1).matrix := by
    intro U hU i j
    have row : ∑ k, U i k ^ 2 = 1 := by
      simpa [Matrix.mul_apply,sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) i) i
    have le : U i j ^ 2 ≤ ∑ k, U i k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (U i k)) (Finset.mem_univ j)
    rw [row] at le
    constructor <;> nlinarith
  have closedO : IsClosed O := by
    change IsClosed {U : Matrix (Fin d) (Fin d) ℝ | U ∈ Matrix.orthogonalGroup (Fin d) ℝ}
    simp only [Matrix.mem_orthogonalGroup_iff]
    exact isClosed_eq (by fun_prop) continuous_const
  have compactO : IsCompact O := isCompact_Icc.matrix.of_isClosed_subset closedO box
  have oneSP : IsSignedPerm (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine ⟨Equiv.refl _, fun _ => 1, by simp, ?_⟩
    intro i j
    simp [Matrix.one_apply, eq_comm]
  letI : Nonempty {P : Matrix (Fin d) (Fin d) ℝ // IsSignedPerm P} := ⟨⟨1,oneSP⟩⟩
  have closedFar : IsClosed {U : Matrix (Fin d) (Fin d) ℝ | δ ≤ distSP U} := by
    have he : {U : Matrix (Fin d) (Fin d) ℝ | δ ≤ distSP U} =
        ⋂ P : {P : Matrix (Fin d) (Fin d) ℝ // IsSignedPerm P}, {U | δ ≤ frobNorm (U - P.val)} := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_iInter,distSP]
      exact le_ciInf_iff (show BddBelow _ from ⟨0, fun x ⟨P,h⟩ => h ▸ Real.sqrt_nonneg _⟩)
    rw [he]
    apply isClosed_iInter
    intro P
    exact isClosed_le continuous_const (by unfold frobNorm; fun_prop)
  have compactK : IsCompact K := compactO.inter_right closedFar
  have cm (r : Fin p) (j : Fin d) : Continuous (fun U => colMass μ (depJac g) U r j) := by
    unfold colMass
    apply Real.continuous_sqrt.comp
    apply continuous_finsetSum
    intro i _
    by_cases hi : i ∈ activeRow μ (depJac g) r <;> simp [Set.indicator, hi] <;> fun_prop
  have pointcount (U) (hu : U ∈ K) : sStar μ (depJac g) <
      supportCount μ (fun z => depJac g z * U) := by
    by_contra! small
    have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := hu.1
    have sp : IsSignedPerm U := by
      classical
      let S := footprint μ (depJac g)
      let B := footprint μ (fun z => depJac g z * U)
      have cols (j : Fin d) : B j = ⋃ i ∈ {i : Fin d | U i j ≠ 0}, S i := by
        classical
        have inactive (f : (Fin d → ℝ) → ℝ) : ¬IsActive μ f ↔ ∀ᵐ z ∂μ, f z = 0 := by
          simp only [IsActive, not_lt, nonpos_iff_eq_zero, ae_iff]
        ext r
        let active := activeRow μ (depJac g) r
        let c := fun i : Fin d => if i ∈ active then U i j else 0
        have outside : ∀ᵐ z ∂μ, ∀ i, i ∉ active → depJac g z r i = 0 := by
          apply ae_all_iff.mpr
          intro i
          by_cases hi : i ∈ active
          · exact Filter.Eventually.of_forall (by simp [hi])
          · have hz := (inactive (fun z => depJac g z r i)).mp hi
            filter_upwards [hz] with z hz using fun _ => hz
        have sum_eq : ∀ᵐ z ∂μ, ∑ i, c i * depJac g z r i = (depJac g z * U) r j := by
          filter_upwards [outside] with z hz
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ active
          · simp [c, hi, mul_comm]
          · simp [c, hi, hz i hi]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        change IsActive μ (fun z => (depJac g z * U) r j) ↔ ∃ i, U i j ≠ 0 ∧ i ∈ active
        constructor
        · intro h
          by_contra hn
          push Not at hn
          have hc : ∀ i, c i = 0 := by
            intro i
            by_cases hi : i ∈ active
            · have hu : U i j = 0 := by by_contra hu; exact hn i hu hi
              simp [c, hi, hu]
            · simp [c, hi]
          apply ((inactive _).mpr ?_) h
          filter_upwards [sum_eq] with z hz
          rw [← hz]
          simp [hc]
        · rintro ⟨i, hu, hi⟩
          by_contra hn
          have hz := (inactive _).mp hn
          have hzero := hfnc r c (fun k hk => by simp [c, show k ∉ active from hk]) (by filter_upwards [sum_eq, hz] with z h1 h2 using h1.trans h2) i
          exact hu (by simpa [c, hi] using hzero)
      have sub (i j) (h : U i j ≠ 0) : S i ⊆ B j := by
        rw [cols]
        exact Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset h (by rfl))
      have count (D : (Fin d → ℝ) → Matrix (Fin p) (Fin d) ℝ) :
          supportCount μ D = ∑ i, (footprint μ D i).ncard := by
        unfold supportCount footprint aeSupport
        simp only [Set.ncard_eq_toFinset_card']
        simp only [Set.toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type_right]
      have bound : ∑ j, (B j).ncard ≤ ∑ i, (S i).ncard := by
        simpa [B, S, count,sStar] using small
      have row (i : Fin d) : ∑ j, U i j ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) i) i
      have col (j : Fin d) : ∑ i, U i j ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) j) j
      let a := fun i j => U i j ^ 2 * ((B j).ncard - ((S i).ncard : ℝ))
      have nonneg (i j) : 0 ≤ a i j := by
        by_cases h : U i j = 0
        · simp [a, h]
        · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Set.ncard_le_ncard (sub i j h)))
      have total : ∑ i, ∑ j, a i j ≤ 0 := by
        simp only [a, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun i j => U i j ^ 2 * ((B j).ncard : ℝ))]
        simp only [← Finset.sum_mul, col, row, one_mul, sub_nonpos]
        exact_mod_cast bound
      have equal (i j) (h : U i j ≠ 0) : S i = B j := by
        have ha : a i j ≤ 0 := calc
          _ ≤ ∑ k, a i k := Finset.single_le_sum (fun k _ => nonneg i k) (Finset.mem_univ j)
          _ ≤ ∑ l, ∑ k, a l k := Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => nonneg l k) (Finset.mem_univ i)
          _ ≤ 0 := total
        have hh : ((B j).ncard : ℝ) - (S i).ncard ≤ 0 := by
          by_contra! hp
          exact (not_lt_of_ge ha) (mul_pos (sq_pos_of_ne_zero h) hp)
        apply Set.eq_of_subset_of_ncard_le (sub i j h)
        exact_mod_cast sub_nonpos.mp hh
      have unique (i k j) (hi : U i j ≠ 0) (hk : U k j ≠ 0) : i = k := by
        by_contra ne
        exact hsd i k ne ((equal i j hi).trans (equal k j hk).symm)
      have ex (i : Fin d) : ∃ j, U i j ≠ 0 := by
        by_contra! hz
        simpa [hz] using row i
      choose f hf using ex
      have inj : Function.Injective f := fun i k e => unique i k (f k) (e ▸ hf i) (hf k)
      let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
      have off (i j) (ne : j ≠ σ i) : U i j = 0 := by
        by_contra h
        obtain ⟨k, rfl⟩ := σ.surjective j
        exact ne (congrArg σ (unique i k _ h (hf k)).symm)
      refine ⟨σ, fun i => U i (σ i), ?_, fun i j => ?_⟩
      · intro i
        have hs : ∑ j, U i j ^ 2 = U i (σ i) ^ 2 := Finset.sum_eq_single _ (fun j _ ne => by simp [off i j ne]) (by simp)
        have hv := (hs.symm.trans (row i))
        exact sq_eq_one_iff.mp hv
      · split_ifs with he
        · rw [he]
        · exact off i j he
    have hle : distSP U ≤ frobNorm (U - U) :=
      ciInf_le (show BddBelow (Set.range (fun P : {P : Matrix (Fin d) (Fin d) ℝ // IsSignedPerm P} => frobNorm (U - P.val))) from
        ⟨0,fun x ⟨P,h⟩ => h ▸ Real.sqrt_nonneg _⟩) ⟨U,sp⟩
    have hzero : distSP U ≤ 0 := by simpa [frobNorm] using hle
    exact hδ.not_ge (hu.2.trans hzero)
  have positive_mass (U : Matrix (Fin d) (Fin d) ℝ) (r j)
      (ha : IsActive μ (fun z => (depJac g z * U) r j)) :
      0 < colMass μ (depJac g) U r j := by
    by_contra! hn
    have zero (i : Fin d) (hi : i ∈ activeRow μ (depJac g) r) : U i j = 0 := by
      have nn (k : Fin d) : 0 ≤ (activeRow μ (depJac g) r).indicator (fun i => U i j ^ 2) k := by
        by_cases h : k ∈ activeRow μ (depJac g) r <;> simp [Set.indicator,h,sq_nonneg]
      have le := Finset.single_le_sum (s := Finset.univ) (fun k _ => nn k) (Finset.mem_univ i)
      rw [Set.indicator_of_mem hi] at le
      have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun k _ => nn k)
      change Real.sqrt _ ≤ 0 at hn
      nlinarith [Real.sqrt_nonneg (∑ k, (activeRow μ (depJac g) r).indicator (fun i => U i j ^ 2) k)]
    have vanish : ∀ᵐ z ∂μ, ∀ i, depJac g z r i * U i j = 0 := by
      apply ae_all_iff.mpr
      intro i
      by_cases hi : i ∈ activeRow μ (depJac g) r
      · simp [zero i hi]
      · have hh : ¬ IsActive μ (fun z => depJac g z r i) := hi
        simp only [IsActive,not_lt,nonpos_iff_eq_zero,← ae_iff] at hh
        filter_upwards [hh] with z hz
        simp_all
    have notactive : ¬ IsActive μ (fun z => (depJac g z * U) r j) := by
      simp only [IsActive,not_lt,nonpos_iff_eq_zero,← ae_iff]
      filter_upwards [vanish] with z hz
      simp [Matrix.mul_apply,hz]
    exact notactive ha
  have kne : K.Nonempty := hK
  suffices h : ∃ b : ℝ, 0 < b ∧ ∀ U ∈ K, b ≤ rhoStarU μ (depJac g) U by
    obtain ⟨b,hb,hl⟩ := h
    exact lt_of_lt_of_le (show (0:EReal) < (b:EReal) by exact_mod_cast hb)
      (le_iInf fun U => le_iInf fun hu => by exact_mod_cast hl U hu)
  let k := sStar μ (depJac g)
  let mass := fun (U : Matrix (Fin d) (Fin d) ℝ) (x : Fin p × Fin d) => colMass μ (depJac g) U x.1 x.2
  let W := fun b : ℝ => ⋃ F : {F : Finset (Fin p × Fin d) // k < F.card},
      ⋂ x ∈ F.val, {U | b < mass U x}
  have op (b : ℝ) : IsOpen (W b) := by
    apply isOpen_iUnion
    intro F
    exact F.val.finite_toSet.isOpen_biInter fun x _ => isOpen_lt continuous_const (cm x.1 x.2)
  have cover : K ⊆ ⋃ b : {b : ℝ // 0 < b}, W b.val := by
    intro U hu
    let F := Finset.univ.filter (fun x : Fin p × Fin d => IsActive μ (fun z => (depJac g z * U) x.1 x.2))
    have big : k < F.card := by simpa [k,F,supportCount,Set.ncard_eq_toFinset_card',Set.toFinset_ofPred] using pointcount U hu
    have nf : F.Nonempty := Finset.card_pos.mp (by omega)
    let V := F.image (mass U)
    have nv : V.Nonempty := nf.image _
    let m := V.min' nv
    have hm : 0 < m := by
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (V.min'_mem nv)
      change 0 < V.min' nv
      rw [← eq]
      exact positive_mass U _ _ (Finset.mem_filter.mp hx).2
    apply Set.mem_iUnion.mpr
    refine ⟨⟨m/2,half_pos hm⟩, Set.mem_iUnion.mpr ⟨⟨F,big⟩,?_⟩⟩
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact fun x hx => (half_lt_self hm).trans_le (V.min'_le _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨B,hB⟩ := compactK.elim_finite_subcover (fun b : {b : ℝ // 0 < b} => W b.val) (fun b => op _) cover
  have bn : B.Nonempty := by
    obtain ⟨U,hu⟩ := kne
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hB hu)
    exact ⟨b,(Set.mem_iUnion.mp hb).choose⟩
  let m := B.min' bn
  refine ⟨m.val,m.property,?_⟩
  intro U hu
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hB hu)
  obtain ⟨hb,hW⟩ := Set.mem_iUnion.mp hb
  apply le_trans (show m.val ≤ b.val from B.min'_le _ hb)
  obtain ⟨F,hF⟩ := Set.mem_iUnion.mp hW
  simp only [Set.mem_iInter,Set.mem_setOf_eq] at hF
  let L := (Finset.univ.val.map (mass U)).sort (· ≥ ·)
  have count : k < L.countP (fun v => decide (b.val < v)) := by
    have hsub : F.val ⊆ Finset.univ.filter (fun x => b.val < mass U x) := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF x hx⟩
    have he : L.countP (fun v => decide (b.val < v)) = (Finset.univ.filter (fun x => b.val < mass U x)).card := by
      rw [← Multiset.coe_countP (p := fun v => b.val < v), show (↑L : Multiset ℝ) = _ from Multiset.sort_eq .., Multiset.countP_map]
      rfl
    rw [he]
    exact F.property.trans_le (Finset.card_le_card hsub)
  have order (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (n : ℕ) (h : n < l.countP (fun v => decide (b.val < v))) :
      b.val < l.getD n 0 := by
    induction l generalizing n with
    | nil => simp at h
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
      by_cases ba : b.val < a
      · cases n with
        | zero => exact ba
        | succ n => apply ih hl; simpa [List.countP_cons,ba] using h
      · have no : l.filter (fun v => decide (b.val < v)) = [] := List.filter_eq_nil_iff.mpr (by
          intro v hv; simp; exact (ha v hv).trans (le_of_not_gt ba))
        simp [List.countP_cons,ba,List.countP_eq_length_filter,no] at h
  exact (order L (Multiset.pairwise_sort ..) k count).le

end DSReg
