-- Prove2me | solution 1 for BeyondConvexity.APTAS.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:37:37.017788+00:00
-- url     : https://prove2.me/submissions/99e863e2-389a-4fec-b76d-cf93b61acb3e

import Definitions.hex_21.hex_bb.Def_BeyondConvexity_APTAS_RasterWitness

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace BeyondConvexity.APTAS

private def coord (vertical : Bool) (x : Point) : ℝ :=
  if vertical then x.2 else x.1

private theorem continuous_coord (vertical : Bool) : Continuous (coord vertical) := by
  cases vertical
  · exact continuous_fst
  · exact continuous_snd

private def extent (vertical : Bool) (S : Set Point) : ℝ :=
  sSup (coord vertical '' S) - sInf (coord vertical '' S)

private theorem span_eq (p : Polygon) :
    p.span = max (extent false p.region) (extent true p.region) := rfl

private theorem coord_sub_bounds {S : Set Point} (hS : IsCompact S)
    (vertical : Bool) {x y : Point} (hx : x ∈ S) (hy : y ∈ S) :
    -(extent vertical S) ≤ coord vertical x - coord vertical y ∧
    coord vertical x - coord vertical y ≤ extent vertical S := by
  have hK := hS.image (continuous_coord vertical)
  have hx' : coord vertical x ∈ coord vertical '' S := mem_image_of_mem _ hx
  have hy' : coord vertical y ∈ coord vertical '' S := mem_image_of_mem _ hy
  have lx := csInf_le hK.bddBelow hx'
  have ly := csInf_le hK.bddBelow hy'
  have ux := le_csSup hK.bddAbove hx'
  have uy := le_csSup hK.bddAbove hy'
  unfold extent
  constructor <;> linarith

private theorem diameter_sq_le (p : Polygon) (hK : IsCompact p.region)
    (hne : p.region.Nonempty) : p.diameter ^ 2 ≤ 2 * p.span ^ 2 := by
  rcases hne with ⟨x₀, hx₀⟩
  let distances : Set ℝ := {d | ∃ x ∈ p.region, ∃ y ∈ p.region, d = euclideanDistance x y}
  have hzero : 0 ∈ distances := by
    exact ⟨x₀, hx₀, x₀, hx₀, by simp [euclideanDistance]⟩
  have hupper : ∀ d ∈ distances, d ≤ Real.sqrt (2 * p.span ^ 2) := by
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hfx := coord_sub_bounds hK false hx hy
    have hfy := coord_sub_bounds hK true hx hy
    have hspan₁ : extent false p.region ≤ p.span := by rw [span_eq]; exact le_max_left _ _
    have hspan₂ : extent true p.region ≤ p.span := by rw [span_eq]; exact le_max_right _ _
    have hsq₁ : (x.1 - y.1) ^ 2 ≤ p.span ^ 2 := by
      apply sq_le_sq'
      · exact (neg_le_neg hspan₁).trans hfx.1
      · exact hfx.2.trans hspan₁
    have hsq₂ : (x.2 - y.2) ^ 2 ≤ p.span ^ 2 := by
      apply sq_le_sq'
      · exact (neg_le_neg hspan₂).trans hfy.1
      · exact hfy.2.trans hspan₂
    unfold euclideanDistance
    exact Real.sqrt_le_sqrt (by linarith)
  have hnonneg : 0 ≤ p.diameter := le_csSup ⟨_, hupper⟩ hzero
  have hle : p.diameter ≤ Real.sqrt (2 * p.span ^ 2) := csSup_le ⟨0, hzero⟩ hupper
  exact (Real.le_sqrt hnonneg (by positivity)).mp hle

private def strip (h phase : ℝ) (i : ℤ) : Set ℝ :=
  Ioo (phase + i * h) (phase + (i + 1) * h)

private theorem interior_gridCell (h : ℝ) (τ : Point) (z : ℤ × ℤ) :
    interior (gridCell h τ z) = strip h τ.1 z.1 ×ˢ strip h τ.2 z.2 := by
  rw [gridCell, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

private theorem dense_strips {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Dense (⋃ i : ℤ, strip h a i) := by
  apply ((countable_range (fun i : ℤ => a + i * h)).dense_compl ℝ).mono
  intro x hx
  let k : ℤ := ⌊(x - a) / h⌋
  have hl : (k : ℝ) ≤ (x - a) / h := Int.floor_le _
  have hu : (x - a) / h < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hleft : a + k * h ≤ x := by linarith [(le_div_iff₀ hh).mp hl]
  have hne : a + k * h ≠ x := fun he => hx ⟨k, he⟩
  have hright : x < a + ((k : ℝ) + 1) * h := by linarith [(div_lt_iff₀ hh).mp hu]
  exact mem_iUnion.2 ⟨k, hleft.lt_of_ne hne, hright⟩

private theorem strips_disjoint {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Pairwise (fun i j : ℤ => Disjoint (strip h a i) (strip h a j)) := by
  have forward : ∀ ⦃i j : ℤ⦄, i < j → Disjoint (strip h a i) (strip h a j) := by
    intro i j hij
    have hs : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hij)
    apply Set.disjoint_left.2
    intro x hx hy
    exact (hx.2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hs hh.le) a)).not_gt hy.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact forward hij
  · exact (forward hji).symm

private def axisIndex (vertical : Bool) (z : ℤ × ℤ) : ℤ :=
  if vertical then z.2 else z.1

private theorem mem_strip_of_mem_cell (vertical : Bool) {h : ℝ} {τ : Point}
    {z : ℤ × ℤ} {x : Point} (hx : x ∈ interior (gridCell h τ z)) :
    coord vertical x ∈ strip h (coord vertical τ) (axisIndex vertical z) := by
  rw [interior_gridCell] at hx
  cases vertical
  · exact hx.1
  · exact hx.2

private theorem exists_cell_in_strip {S : Set Point} (hS : closure (interior S) = S)
    {h : ℝ} (hh : 0 < h) (τ : Point) (vertical : Bool) (i : ℤ)
    {x : Point} (hx : x ∈ S) (hxi : coord vertical x ∈ strip h (coord vertical τ) i) :
    ∃ z : ℤ × ℤ, axisIndex vertical z = i ∧
      (interior (gridCell h τ z) ∩ interior S).Nonempty := by
  let U := coord vertical ⁻¹' strip h (coord vertical τ) i
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_coord vertical)
  rw [← hS] at hx
  have hne : (U ∩ interior S).Nonempty := (mem_closure_iff.mp hx) U hU hxi
  have hd := (dense_strips hh τ.1).prod (dense_strips hh τ.2)
  obtain ⟨y, hy, hy₁, hy₂⟩ := hd.inter_open_nonempty _ (hU.inter isOpen_interior) hne
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy₁
  obtain ⟨l, hl⟩ := mem_iUnion.mp hy₂
  let z : ℤ × ℤ := (k, l)
  have hyz : y ∈ interior (gridCell h τ z) := by rw [interior_gridCell]; exact ⟨hk, hl⟩
  refine ⟨z, ?_, y, hyz, hy.2⟩
  by_contra hne'
  exact Set.disjoint_left.mp (strips_disjoint hh _ hne') (mem_strip_of_mem_cell vertical hyz) hy.1

private theorem gridCover_finite {S : Set Point} (hS : IsCompact S)
    (h : ℝ) (τ : Point) : volume (gridCover h τ S) ≠ ∞ := by
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : Point)
  have hsubset : gridCover h τ S ⊆ Metric.closedBall 0 (r + h) := by
    intro x hx
    simp only [gridCover, mem_iUnion] at hx
    obtain ⟨z, ⟨y, hy, hyS⟩, hx⟩ := hx
    have hyC := interior_subset hy
    have hxy : dist x y ≤ h := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
      change (_ ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ _) ∧ (_ ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ _)
      obtain ⟨⟨hx₁, hx₁'⟩, hx₂, hx₂'⟩ := hx
      obtain ⟨⟨hy₁, hy₁'⟩, hy₂, hy₂'⟩ := hyC
      constructor <;> constructor <;> linarith only [hx₁, hx₁', hx₂, hx₂', hy₁, hy₁', hy₂, hy₂']
    rw [Metric.mem_closedBall]
    have hy0 : dist y 0 ≤ r := hr (interior_subset hyS)
    linarith [dist_triangle x y 0]
  exact ne_of_lt ((measure_mono hsubset).trans_lt
    ((isCompact_closedBall (0 : Point) (r + h)).measure_lt_top))

private theorem open_cell_area {h : ℝ} (hh : 0 < h) (τ : Point) (z : ℤ × ℤ) :
    area (interior (gridCell h τ z)) = h ^ 2 := by
  rw [interior_gridCell]
  change (volume.prod volume).real (strip h τ.1 z.1 ×ˢ strip h τ.2 z.2) = _
  rw [measureReal_prod_prod]
  simp only [strip, measureReal_def, Real.volume_Ioo]
  have hwidth (a : ℝ) (k : ℤ) : a + ((k : ℝ) + 1) * h - (a + k * h) = h := by ring
  rw [hwidth, hwidth, ENNReal.toReal_ofReal hh.le, sq]

private theorem aligned_columns_area {S : Set Point} (hK : IsCompact S)
    (hConnected : IsConnected S) (hClosure : closure (interior S) = S)
    {h : ℝ} (hh : 0 < h) (τ : Point) (vertical : Bool) (N : ℕ)
    (hPhase : coord vertical τ = sInf (coord vertical '' S))
    (hFit : (N : ℝ) * h ≤ extent vertical S) :
    (N : ℝ) * h ^ 2 ≤ area (gridCover h τ S) := by
  let K := coord vertical '' S
  have hImageK : IsCompact K := hK.image (continuous_coord vertical)
  have hImageNe : K.Nonempty := hConnected.nonempty.image _
  have hInterval : Icc (sInf K) (sSup K) ⊆ K :=
    (hConnected.isPreconnected.image _ (continuous_coord vertical).continuousOn).ordConnected.out
      (hImageK.sInf_mem hImageNe) (hImageK.sSup_mem hImageNe)
  have hTouch (i : Fin N) : ∃ z : ℤ × ℤ, axisIndex vertical z = (i.val : ℤ) ∧
      (interior (gridCell h τ z) ∩ interior S).Nonempty := by
    let a := coord vertical τ
    let mid := a + ((i.val : ℝ) + 1 / 2) * h
    have hLeft : a + (i.val : ℝ) * h < mid := by dsimp [mid]; nlinarith only [hh]
    have hRight : mid < a + ((i.val : ℝ) + 1) * h := by dsimp [mid]; nlinarith only [hh]
    have hIndex : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hEnd : a + ((i.val : ℝ) + 1) * h ≤ sSup K := by
      have hle := (mul_le_mul_of_nonneg_right hIndex hh.le).trans hFit
      change coord vertical τ + _ ≤ _
      rw [hPhase]
      unfold extent at hle
      change sInf K + _ ≤ sSup K
      linarith only [hle]
    have hStart : sInf K ≤ a + (i.val : ℝ) * h := by
      rw [← hPhase]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    obtain ⟨x, hx, hmid⟩ := hInterval ⟨hStart.trans hLeft.le, hRight.le.trans hEnd⟩
    apply exists_cell_in_strip hClosure hh τ vertical (i.val : ℤ) hx
    change coord vertical x ∈ Ioo _ _
    rw [hmid, Int.cast_natCast]
    exact ⟨hLeft, hRight⟩
  choose cell hIndex hTouching using hTouch
  let boxes (i : Fin N) := interior (gridCell h τ (cell i))
  have hboxes (i : Fin N) : boxes i ⊆ gridCover h τ S := by
    intro x hx
    exact mem_iUnion.2 ⟨cell i, mem_iUnion.2 ⟨hTouching i, interior_subset hx⟩⟩
  have hDisj : Pairwise (fun i j : Fin N => Disjoint (boxes i) (boxes j)) := by
    intro i j hij
    have hne : axisIndex vertical (cell i) ≠ axisIndex vertical (cell j) := by
      rw [hIndex i, hIndex j]
      exact fun he => hij (Fin.ext (by exact_mod_cast he))
    exact Set.disjoint_left.2 fun x hx hy =>
      Set.disjoint_left.mp (strips_disjoint hh _ hne)
        (mem_strip_of_mem_cell vertical hx) (mem_strip_of_mem_cell vertical hy)
  have hArea : area (⋃ i, boxes i) = (N : ℝ) * h ^ 2 := by
    change volume.real (⋃ i, boxes i) = _
    rw [measureReal_iUnion_fintype hDisj (fun _ => isOpen_interior.measurableSet)
      (fun i => ne_of_lt ((measure_mono (hboxes i)).trans_lt
        (lt_top_iff_ne_top.mpr (gridCover_finite hK h τ))))]
    change (∑ i : Fin N, area (interior (gridCell h τ (cell i)))) = _
    simp [open_cell_area hh]
  rw [← hArea]
  exact measureReal_mono (iUnion_subset hboxes) (gridCover_finite hK h τ)

end BeyondConvexity.APTAS

open BeyondConvexity.APTAS

theorem solution (P : Set Polygon) (resolution : ℚ → ℚ)
    (hRaster : RasterWitness P resolution) :
    0 < bulkConstant resolution ∧
      ∀ p ∈ P, p.Valid →
        (bulkConstant resolution : ℝ) * p.diameter ^ 2 ≤ area p.region := by
  have hResolution := (hRaster.2.1 (1 / 2) (by norm_num) (by norm_num)).1
  let q : ℚ := min (resolution (1 / 2)) (1 / 2)
  let c : ℝ := q
  have hq : 0 < q := lt_min_iff.mpr ⟨hResolution, by norm_num⟩
  have hc : 0 < c := by
    dsimp only [c]
    exact_mod_cast hq
  have hqHalf : q ≤ 1 / 2 := min_le_right _ _
  have hqResolution : q ≤ resolution (1 / 2) := min_le_left _ _
  have hHalfCast : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hcHalf : c ≤ 1 / 2 := by
    rw [← hHalfCast]
    exact Rat.cast_le.mpr hqHalf
  have hcResolution : c ≤ (resolution (1 / 2) : ℝ) := by
    dsimp only [c]
    exact_mod_cast hqResolution
  have hConstant : (bulkConstant resolution : ℝ) = c / 6 := by
    change (((1 / 6 : ℚ) * q : ℚ) : ℝ) = c / 6
    push_cast
    change 1 / 6 * c = c / 6
    ring
  refine ⟨mul_pos (by norm_num) hq, ?_⟩
  intro p hp hValid
  have hGeometry := hValid
  obtain ⟨_, _, _, _, hK, hConnected, _, hClosure⟩ := hGeometry
  have hDiam := diameter_sq_le p hK hConnected.nonempty
  obtain ⟨x, hx⟩ := hConnected.nonempty
  have hbNonneg : 0 ≤ p.span := by
    have hh := (coord_sub_bounds hK false hx hx).2
    rw [sub_self] at hh
    exact hh.trans (by rw [span_eq]; exact le_max_left _ _)
  by_cases hb : 0 < p.span
  · let h := c * p.span
    let τ : Point := (sInf (Prod.fst '' p.region), sInf (Prod.snd '' p.region))
    let N : ℕ := ⌊p.span / h⌋₊
    have hh : 0 < h := mul_pos hc hb
    have hFit : (N : ℝ) * h ≤ p.span :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hb.le hh.le))
    have h2 : 2 ≤ p.span / h := by
      apply (le_div_iff₀ hh).2
      have hle := mul_le_mul_of_nonneg_right hcHalf hb.le
      dsimp [h]
      linarith only [hle]
    have hFloor : p.span / h / 2 ≤ (N : ℝ) := by
      have hNext : p.span / h < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [hNext, h2]
    have hCells : (N : ℝ) * h ^ 2 ≤ area (gridCover h τ p.region) := by
      have hAxis : ∃ vertical : Bool, extent vertical p.region = p.span := by
        rw [span_eq]
        rcases le_total (extent false p.region) (extent true p.region) with hxy | hyx
        · exact ⟨true, (max_eq_right hxy).symm⟩
        · exact ⟨false, (max_eq_left hyx).symm⟩
      obtain ⟨vertical, hExtent⟩ := hAxis
      have hPhase : coord vertical τ = sInf (coord vertical '' p.region) := by
        cases vertical <;> rfl
      exact aligned_columns_area hK hConnected hClosure hh τ vertical N hPhase (by rwa [hExtent])
    have hLower : c * p.span ^ 2 / 2 ≤ area (gridCover h τ p.region) := by
      have hCancel : (p.span / h) * h = p.span := div_mul_cancel₀ _ hh.ne'
      calc
        c * p.span ^ 2 / 2 = p.span * h / 2 := by dsimp [h]; ring
        _ = (p.span / h / 2) * h ^ 2 := by
          calc
            p.span * h / 2 = ((p.span / h) * h) * h / 2 := by rw [hCancel]
            _ = _ := by ring
        _ ≤ (N : ℝ) * h ^ 2 := mul_le_mul_of_nonneg_right hFloor (sq_nonneg h)
        _ ≤ _ := hCells
    have hAllowed : h ≤ (resolution (1 / 2) : ℝ) * p.span :=
      mul_le_mul_of_nonneg_right hcResolution hb.le
    have hExcess := hRaster.2.2 (1 / 2) (by norm_num) (by norm_num) p hp hValid 0 h τ hh hAllowed
    have hTranslate : BeyondConvexity.APTAS.translate 0 p.region = p.region := by
      simp [BeyondConvexity.APTAS.translate]
    rw [hTranslate, hHalfCast] at hExcess
    let V := gridCover h τ p.region
    have hV : V ⊆ p.region ∪ (V \ p.region) := by
      intro y hy
      by_cases hyP : y ∈ p.region
      · exact Or.inl hyP
      · exact Or.inr ⟨hy, hyP⟩
    have hDiffFinite : volume (V \ p.region) < ∞ :=
      (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr (gridCover_finite hK h τ))
    have hUnionFinite := measure_union_lt_top hK.measure_lt_top hDiffFinite
    have hUpper : area V ≤ area p.region + area (V \ p.region) :=
      (measureReal_mono hV hUnionFinite.ne).trans (measureReal_union_le _ _)
    have hArea : c * p.span ^ 2 / 3 ≤ area p.region := by
      change c * p.span ^ 2 / 2 ≤ area V at hLower
      change area (V \ p.region) ≤ (1 / 2 : ℝ) * area p.region at hExcess
      linarith only [hLower, hUpper, hExcess]
    rw [hConstant]
    have hScale := mul_le_mul_of_nonneg_left hDiam hc.le
    linarith only [hScale, hArea]
  · have hbZero : p.span = 0 := le_antisymm (le_of_not_gt hb) hbNonneg
    rw [hbZero] at hDiam
    have hZero : p.diameter ^ 2 = 0 := le_antisymm (by simpa using hDiam) (sq_nonneg _)
    rw [hZero, mul_zero]
    exact ENNReal.toReal_nonneg
