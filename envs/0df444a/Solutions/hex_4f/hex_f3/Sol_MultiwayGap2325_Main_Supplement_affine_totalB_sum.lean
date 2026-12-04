-- Prove2me | solution 1 for MultiwayGap2325.Main.Supplement.affine_totalB_sum
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:44:27.019613+00:00
-- url     : https://prove2.me/submissions/0fd6ef9b-6277-4044-98cd-65fad9f5f63b

import Definitions.hex_06.hex_ec.Def_MultiwayGap2325_Main_Supplement_AffineData

/-!
Formalization of Theorem 6.1, equation (25) (first expression for B), of the integrality-gap
paper for minimum multiway cut (mission "An Integrality-Gap Lower Bound of 1.2325").
Each terminal facet `{x ∈ Ω_S : x_i = T}` in the facet chart is the corner simplex
`{y ≥ 0, ∑ y ≤ 1 - T}` in `|S| - 2` coordinates (as `T > 1/2`), of volume
`(1-T)^(r-2)/(r-2)!`. The terminal density is the constant `affineScale q T r`, there are
`C(q,r)` faces of size `r` and `r` facets per face, and
`C(q,r) · r · affineScale q T r · (1-T)^(r-2)/(r-2)! = (rT-1) z^(r-2)/(r-1)!`.
The simplex volume is proved by induction on the dimension with Fubini.
-/

open MeasureTheory Set
open scoped BigOperators

namespace MWGAffineAux

/-- Closed corner simplex of size `a`. -/
def simplex (ι : Type*) [Fintype ι] (a : ℝ) : Set (ι → ℝ) :=
  {y | (∀ k, 0 ≤ y k) ∧ ∑ k, y k ≤ a}

lemma simplex_closed (ι : Type*) [Fintype ι] (a : ℝ) : IsClosed (simplex ι a) := by
  simp only [simplex, setOf_and, setOf_forall]
  exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma simplex_empty {ι : Type*} [Fintype ι] {a : ℝ} (ha : a < 0) : simplex ι a = ∅ := by
  ext y
  simp only [simplex, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro h
  exact lt_of_lt_of_le ha (Finset.sum_nonneg fun k _ => h k)

lemma vol_simplex_fin (n : ℕ) : ∀ a : ℝ, 0 ≤ a →
    volume (simplex (Fin n) a) = ENNReal.ofReal (a ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro a ha
    have : simplex (Fin 0) a = univ := by ext y; simp [simplex, ha]
    rw [this]
    simp [MeasureTheory.volume_pi]
  | succ n ih =>
    intro a ha
    have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    set X : Set (ℝ × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ p.2 ∈ simplex (Fin n) (a - p.1)} with hX
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' X =
        simplex (Fin (n + 1)) a := by
      ext y
      simp only [hX, simplex, mem_preimage, mem_setOf_eq, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.removeNth_apply,
        Fin.succAbove_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨h0, h1⟩, by linarith⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0, h1, by linarith⟩
    have hXc : IsClosed X := by
      have : X = {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩
          ((⋂ k, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 k}) ∩ {p | ∑ k, p.2 k ≤ a - p.1}) := by
        ext p; simp [hX, simplex]
      rw [this]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    rw [← hpre, e.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_apply hXc.measurableSet]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' X) =
        (Icc 0 a).indicator (fun t => ENNReal.ofReal ((a - t) ^ n / n.factorial)) t := by
      intro t
      by_cases ht0 : 0 ≤ t
      · by_cases hta : t ≤ a
        · have : Prod.mk t ⁻¹' X = simplex (Fin n) (a - t) := by
            ext z; simp [hX, ht0]
          rw [this, ih _ (by linarith), indicator_of_mem (mem_Icc.2 ⟨ht0, hta⟩)]
        · have : Prod.mk t ⁻¹' X = ∅ := by
            ext z; simp [hX, ht0, simplex_empty (show a - t < 0 by linarith)]
          rw [this, indicator_of_notMem (by simp [mem_Icc]; intro; linarith)]
          simp
      · have : Prod.mk t ⁻¹' X = ∅ := by ext z; simp [hX, ht0]
        rw [this, indicator_of_notMem (by simp [mem_Icc]; intro h; linarith)]
        simp
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
          (fun x => x ^ n), integral_pow]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        have : 0 ≤ a - t := by linarith [ht.2]
        positivity

lemma vol_simplex (ι : Type*) [Fintype ι] (a : ℝ) (ha : 0 ≤ a) :
    volume (simplex ι a) =
      ENNReal.ofReal (a ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  set n := Fintype.card ι
  let f := Fintype.equivFin ι
  have e := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) f
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) f) ⁻¹' simplex (Fin n) a =
      simplex ι a := by
    ext y
    have hE : ∀ i, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) f y) (f i) = y i := by
      intro i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp only [simplex, mem_preimage, mem_setOf_eq]
    rw [f.surjective.forall, ← f.sum_comp]
    simp only [hE]
  rw [← hpre, e.measure_preimage_equiv, vol_simplex_fin n a ha]

open MultiwayGap2325.Main.Supplement

lemma pivot_mem {q : ℕ} (S : Face q) : pivot S ∈ S.val := Finset.min'_mem _ _

lemma facetPivot_mem {q : ℕ} (S : Face q) {i : Fin q} (hi : i ∈ S.val) :
    facetPivot S i ∈ S.val.erase i := by
  have hne : (S.val.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; have := S.property; omega
  rw [facetPivot, dif_pos hne]
  exact Finset.min'_mem _ _

lemma card_facetCoords {q : ℕ} (S : Face q) {i : Fin q} (hi : i ∈ S.val) :
    Fintype.card (FacetCoordinates S i) = S.val.card - 2 := by
  rw [Fintype.card_subtype, show S.val.card - 2 = ((S.val.erase i).erase (facetPivot S i)).card by
    rw [Finset.card_erase_of_mem (facetPivot_mem S hi), Finset.card_erase_of_mem hi]; omega]
  congr 1; ext j; simp; tauto

lemma omega_closed {q : ℕ} (T : ℝ) (S : Face q) : IsClosed (omega T S) := by
  have : omega T S = (⋂ i, ⋂ (_ : i ∉ S.val), {x : Vec q | x i = 0}) ∩
      {x | ∑ i ∈ S.val, x i = 1} ∩
      ⋂ i, ⋂ (_ : i ∈ S.val), ({x : Vec q | 0 ≤ x i} ∩ {x | x i ≤ T}) := by
    ext x; simp [omega, hull]
  rw [this]
  refine ((isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const))

lemma terminalFacet_closed {q : ℕ} (T : ℝ) (S : Face q) (i : Fin q) :
    IsClosed (terminalFacet T S i) :=
  (omega_closed T S).inter (isClosed_eq (continuous_apply i) continuous_const)

lemma facetLift_measurable {q : ℕ} (T : ℝ) (S : Face q) (i : Fin q) :
    Measurable (facetLift T S i) := by
  refine measurable_pi_lambda _ fun j => ?_
  simp only [facetLift]
  split_ifs
  · exact measurable_const
  · fun_prop
  · exact measurable_pi_apply _
  · exact measurable_const

lemma facet_preimage {q : ℕ} (T : ℝ) (hT0 : 1 / 2 < T) (S : Face q) {i : Fin q}
    (hi : i ∈ S.val) :
    facetLift T S i ⁻¹' terminalFacet T S i = simplex (FacetCoordinates S i) (1 - T) := by
  have hfp := facetPivot_mem S hi
  set fp := facetPivot S i with hfpdef
  have hfpi : fp ≠ i := Finset.ne_of_mem_erase hfp
  have hfpS : fp ∈ S.val := Finset.mem_of_mem_erase hfp
  ext y
  set x := facetLift T S i y with hx
  have hxi : x i = T := by simp [hx, facetLift]
  have hxfp : x fp = 1 - T - ∑ k, y k := by simp [hx, facetLift, hfpi, ← hfpdef]
  have hxk : ∀ k : FacetCoordinates S i, x k.val = y k := by
    intro k
    obtain ⟨j, hjS, hji, hjfp⟩ := k
    have hjfp' : j ≠ fp := hjfp
    simp [hx, facetLift, hji, hjS, ← hfpdef, hjfp']
  have hxout : ∀ j, j ∉ S.val → x j = 0 := by
    intro j hj
    have h1 : j ≠ i := fun h => hj (h ▸ hi)
    have h2 : j ≠ fp := fun h => hj (h ▸ hfpS)
    simp [hx, facetLift, h1, ← hfpdef, h2, hj]
  have hrest : ∑ j ∈ (S.val.erase i).erase fp, x j = ∑ k, y k := by
    rw [Finset.sum_subtype ((S.val.erase i).erase fp)
      (p := fun j => j ∈ S.val ∧ j ≠ i ∧ j ≠ facetPivot S i) (by intro j; simp; tauto)]
    exact Finset.sum_congr rfl fun k _ => hxk k
  have hsum : ∑ j ∈ S.val, x j = 1 := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hfp, hrest, hxi, hxfp]
    ring
  have hcases : ∀ j ∈ S.val, j = i ∨ j = fp ∨ ∃ k : FacetCoordinates S i, k.val = j := by
    intro j hj
    by_cases h1 : j = i
    · exact Or.inl h1
    by_cases h2 : j = fp
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨⟨j, hj, h1, h2⟩, rfl⟩)
  simp only [mem_preimage, terminalFacet, omega, hull, simplex, mem_setOf_eq]
  rw [← hx]
  constructor
  · rintro ⟨⟨-, hb⟩, -⟩
    refine ⟨fun k => ?_, ?_⟩
    · rw [← hxk k]; exact (hb k.val k.property.1).1
    · have := (hb fp hfpS).1; rw [hxfp] at this; linarith
  · rintro ⟨h0, hs⟩
    refine ⟨⟨⟨hxout, hsum⟩, fun j hj => ?_⟩, hxi⟩
    have hsum0 : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ => h0 k
    rcases hcases j hj with rfl | rfl | ⟨k, rfl⟩
    · rw [hxi]; exact ⟨by linarith, le_rfl⟩
    · rw [hxfp]; constructor <;> linarith
    · rw [hxk k]
      have := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k)
      constructor <;> linarith [h0 k]

lemma facet_mass {q : ℕ} (T : ℝ) (hT0 : 1 / 2 < T) (hT1 : T < 1) (S : Face q) {i : Fin q}
    (hi : i ∈ S.val) :
    (facetMeasure T S i).real univ = (1 - T) ^ (S.val.card - 2) / (S.val.card - 2).factorial := by
  rw [Measure.real, facetMeasure, Measure.restrict_apply_univ,
    Measure.map_apply (facetLift_measurable T S i) (terminalFacet_closed T S i).measurableSet,
    facet_preimage T hT0 S hi, vol_simplex _ _ (by linarith), card_facetCoords S hi,
    ENNReal.toReal_ofReal]
  have : 0 ≤ 1 - T := by linarith
  positivity

lemma face_sum {q : ℕ} (g : ℕ → ℝ) :
    ∑ S : Face q, g S.val.card = ∑ r ∈ Finset.Icc 2 q, (q.choose r : ℝ) * g r := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin q) => 2 ≤ S.card)
    (p := fun S => 2 ≤ S.card) (by simp) (fun S => g S.card)]
  rw [Finset.sum_filter, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun m => if 2 ≤ m then g m else 0), Finset.card_univ,
    Fintype.card_fin]
  simp only [smul_ite, smul_zero]
  rw [← Finset.sum_filter]
  have : (Finset.range (q + 1)).filter (fun m => 2 ≤ m) = Finset.Icc 2 q := by
    ext m; simp; omega
  rw [this]
  simp [nsmul_eq_mul]

end MWGAffineAux

open MultiwayGap2325.Main.Supplement MWGAffineAux


theorem solution (q : ℕ) (hq : 2 ≤ q) (T : ℝ)
    (hT0 : 1 / 2 < T) (hT1 : T < 1) :
    totalB T (affineData q T).weighting = affineBSum q T := by
  have hT : 0 < T := by linarith
  have h1T : 0 < 1 - T := by linarith
  have hS : ∀ S : Face q, ∑ i ∈ S.val, ∫ x, (affineData q T).weighting.terminal S i x
      ∂facetMeasure T S i = S.val.card * (affineScale q T S.val.card *
        ((1 - T) ^ (S.val.card - 2) / (S.val.card - 2).factorial)) := by
    intro S
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show (affineData q T).weighting.terminal S i = fun _ => affineScale q T S.val.card
        from rfl, integral_const, smul_eq_mul, facet_mass T hT0 hT1 S hi, mul_comm]]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [totalB, Finset.sum_congr rfl fun S _ => hS S,
    face_sum (fun r => (r : ℝ) * (affineScale q T r * ((1 - T) ^ (r - 2) / (r - 2).factorial))),
    affineBSum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr2, hrq⟩ := Finset.mem_Icc.1 hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = s + 2 + t := ⟨q - (s + 2), by omega⟩
  have hc := Nat.choose_mul_factorial_mul_factorial (show s + 2 ≤ s + 2 + t by omega)
  simp only [Nat.add_sub_cancel, show s + 2 + t - (s + 2) = t by omega,
    show s + 2 - 1 = s + 1 by omega] at hc ⊢
  have hc' : ((s + 2 + t).choose (s + 2) : ℝ) * (s + 2).factorial * t.factorial =
      (s + 2 + t).factorial := by exact_mod_cast hc
  rw [affineScale, affineZ]
  simp only [Nat.add_sub_cancel, show s + 2 + t - (s + 2) = t by omega]
  have hch : ((s + 2 + t).choose (s + 2) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrq).ne'
  rw [← hc', Nat.factorial_succ (s + 1)]
  push_cast
  rw [div_pow]
  field_simp
  ring
