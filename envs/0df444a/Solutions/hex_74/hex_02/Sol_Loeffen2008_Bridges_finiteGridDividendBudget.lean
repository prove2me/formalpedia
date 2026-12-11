-- Prove2me | solution 1 for Loeffen2008.Bridges.finiteGridDividendBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:45.913205+00:00
-- url     : https://prove2.me/submissions/a308dbf9-0dc1-45f8-b684-8d5ba17f274c

import Theorems.hex_4c.hex_3f.Thm_Loeffen2008_Bridges_discountedLiveStepCashBound
import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ B : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) (hB : x+δ ≤ B)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hRad : Adapted 𝓕 (rightLimit D))
    (hRuin : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ruinTime X x D ω})
    (n : ℕ) (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (d e : ℕ → ℝ≥0∞) (hd0 : d 0 = 1) (α : ℝ≥0∞)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hSlope : ∀ y z : ℝ, y ∈ Icc δ B → z ∈ Icc δ B → y ≤ z →
      α*ENNReal.ofReal (z-y)+f y ≤ f z)
    (hStep : ∀ i < n, ∀ y ∈ Icc δ B,
      d (i+1)*(∫⁻ w, f (y+X.X (u (i+1)-u i) w) ∂P) ≤ d i*f y+e i) :
    let live := fun i : ℕ => {ω | ∀ j ≤ i, (u j : ℝ≥0∞) < ruinTime X x D ω ∧
      x+δ+X.X (u j) ω ≤ B}
    (∫⁻ ω, α*ENNReal.ofReal (rightLimit D 0 ω) + ∑ i ∈ Finset.range n,
      if ω ∈ live (i+1) then d (i+1)*
        (α*ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω)) else 0 ∂P) ≤
      f (x+δ) + ∑ i ∈ Finset.range n, e i := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let R (i : ℕ) := rightLimit D (u i)
  let Y (i : ℕ) := fun ω => x+δ+X.X (u i) ω-R i ω
  let live (i : ℕ) : Set Ω := {ω | ∀ j ≤ i,
    (u j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u j) ω ≤ B}
  let C (i : ℕ) := fun ω => if ω ∈ live (i+1) then d (i+1)*
    (α*ENNReal.ofReal (R (i+1) ω-R i ω)) else 0
  let V (i : ℕ) := fun ω => if ω ∈ live i then d i*f (Y i ω) else 0
  let I := fun ω => α*ENNReal.ofReal (R 0 ω)
  have hM (ω : Ω) : Monotone (fun t => D t ω) := hD.1.2.1 ω
  have hDz (ω : Ω) : ∀ t, 0 ≤ D t ω := by
    intro t
    simpa [hD.1.1 ω] using (hM ω) (zero_le : (0:ℝ≥0) ≤ t)
  have hRz (i : ℕ) (ω : Ω) : 0 ≤ R i ω := le_ciInf (fun s => hDz ω s)
  have hRmon (i : ℕ) (ω : Ω) : R i ω ≤ R (i+1) ω := by
    apply le_ciInf
    intro s
    have hb : BddBelow (Set.range (fun z : Ioi (u i) => D z ω)) :=
      ⟨0, by rintro _ ⟨z,rfl⟩; exact hDz ω z⟩
    exact ciInf_le hb (⟨s.1,(hu (by omega : i ≤ i+1)).trans_lt s.2⟩ : Ioi (u i))
  have hPost (i : ℕ) (ω : Ω)
      (hi : u i = 0 ∨ (u i : ℝ≥0∞) < ruinTime X x D ω) : R i ω ≤ x+X.X (u i) ω := by
    have hh := hD.2 ω (u i) hi
    unfold riskProcess at hh
    dsimp [R]
    linarith
  have hRme (i : ℕ) : Measurable[𝓕 (u i)] (R i) := hRad (u i)
  have hYme (i : ℕ) : Measurable[𝓕 (u i)] (Y i) :=
    ((X.adapted (u i)).const_add (x+δ)).sub (hRme i)
  have hYg (i : ℕ) : Measurable (Y i) := (hYme i).mono (𝓕.le _) le_rfl
  have hRg (i : ℕ) : Measurable (R i) := (hRme i).mono (𝓕.le _) le_rfl
  have hLg (i : ℕ) : MeasurableSet[𝓕 (u i)] (live i) := by
    have H : live i = ⋂ (j : ℕ) (_ : j ≤ i),
        {ω | (u j : ℝ≥0∞) < ruinTime X x D ω} ∩ {ω | x+δ+X.X (u j) ω ≤ B} := by
      ext ω
      simp only [live,mem_iInter,mem_inter_iff,mem_setOf_eq]
    rw [H]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro hj
    exact 𝓕.mono (hu hj) _ ((hRuin (u j)).inter
      (measurableSet_le ((X.adapted (u j)).const_add (x+δ)) measurable_const))
  have hLgg (i : ℕ) : MeasurableSet (live i) := 𝓕.le _ _ (hLg i)
  have hClip (i : ℕ) : live (i+1) ⊆ live i := by
    intro ω hω j hj
    exact hω j (by omega)
  have hBand (i : ℕ) (ω : Ω) (hω : ω ∈ live i) : Y i ω ∈ Icc δ B := by
    have h := hω i le_rfl
    have Hp := hPost i ω (Or.inr h.1)
    have Hr := hRz i ω
    change δ ≤ Y i ω ∧ Y i ω ≤ B
    dsimp [Y]
    exact ⟨by linarith,by linarith [h.2]⟩
  have hPath (i : ℕ) (ω : Ω) (hω : ω ∈ live (i+1)) :
      α*ENNReal.ofReal (R (i+1) ω-R i ω) + f (Y (i+1) ω) ≤
        f (Y i ω+(X.X (u (i+1)) ω-X.X (u i) ω)) := by
    let G := Y i ω+(X.X (u (i+1)) ω-X.X (u i) ω)
    have HG : G = Y (i+1) ω + (R (i+1) ω-R i ω) := by dsimp [G,Y]; ring
    have hr := hRmon i ω
    have hn := hBand (i+1) ω hω
    have huB := (hω (i+1) le_rfl).2
    have hraw : G = x+δ+X.X (u (i+1)) ω-R i ω := by dsimp [G,Y]; ring
    have hg : G ∈ Icc δ B := ⟨by linarith [hn.1],by linarith [hRz i ω]⟩
    have HH := hSlope (Y (i+1) ω) G hn hg (by linarith)
    change _ ≤ f G
    have HD : G-Y (i+1) ω = R (i+1) ω-R i ω := by linarith
    simpa only [HD] using HH
  have hCM (i : ℕ) : Measurable (C i) :=
    (measurable_const.mul (measurable_const.mul
      (ENNReal.measurable_ofReal.comp ((hRg (i+1)).sub (hRg i))))).piecewise (hLgg (i+1)) measurable_const
  have hVM (i : ℕ) : Measurable (V i) :=
    (measurable_const.mul (hf.comp (hYg i))).piecewise (hLgg i) measurable_const
  have hStep' (i : ℕ) (hi : i < n) :
      (∫⁻ ω, C i ω ∂P)+(∫⁻ ω, V (i+1) ω ∂P) ≤
        (∫⁻ ω, V i ω ∂P)+e i := by
    have HE (j : ℕ) : V j = fun ω => @ite _ (ω ∈ live j) (Classical.propDecidable _) (d j*f (Y j ω)) 0 := by
      funext ω
      by_cases hw : ω ∈ live j <;> simp [V,hw]
    have HC : C i = fun ω => @ite _ (ω ∈ live (i+1)) (Classical.propDecidable _)
        (d (i+1)*(α*ENNReal.ofReal (R (i+1) ω-R i ω))) 0 := by
      funext ω
      by_cases hw : ω ∈ live (i+1) <;> simp [C,hw]
    rw [HC,HE i,HE (i+1)]
    exact (Loeffen2008.Bridges.discountedLiveStepCashBound X (u i) (u (i+1)) (hu (by omega)) (Y i) (Y (i+1))
      (fun ω => α*ENNReal.ofReal (R (i+1) ω-R i ω)) (hYme i) (hYg (i+1))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp ((hRg (i+1)).sub (hRg i))))
      (live i) (live (i+1)) (hLg i) (hLgg (i+1)) (hClip i) f hf
      (d i) (d (i+1)) (e i) (hPath i) (fun ω hω => hStep i hi _ (hBand i ω hω)))
  have hStepSum : ∀ m ≤ n, (∑ i ∈ Finset.range m, ∫⁻ ω, C i ω ∂P) +
      (∫⁻ ω, V m ω ∂P) ≤ (∫⁻ ω, V 0 ω ∂P) + ∑ i ∈ Finset.range m, e i := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      let S := ∑ i ∈ Finset.range m, ∫⁻ ω, C i ω ∂P
      let E := ∑ i ∈ Finset.range m, e i
      change S+(∫⁻ ω, C m ω ∂P)+(∫⁻ ω, V (m+1) ω ∂P) ≤ (∫⁻ ω, V 0 ω ∂P)+(E+e m)
      calc
        _ = S+((∫⁻ ω, C m ω ∂P)+(∫⁻ ω, V (m+1) ω ∂P)) := by ac_rfl
        _ ≤ S+((∫⁻ ω, V m ω ∂P)+e m) := add_le_add le_rfl (hStep' m (by omega))
        _ = (S+(∫⁻ ω, V m ω ∂P))+e m := by ac_rfl
        _ ≤ ((∫⁻ ω, V 0 ω ∂P)+E)+e m := add_le_add (ih (by omega)) le_rfl
        _ = _ := by ac_rfl
  have hZero (ω : Ω) : I ω + V 0 ω ≤ f (x+δ) := by
    have Hr := hRz 0 ω
    have P := hPost 0 ω (Or.inl hu0)
    have hz : X.X (u 0) ω = 0 := by rw [hu0,X.X_zero]
    have R0 : R 0 ω ≤ x := by linarith
    have HY : Y 0 ω = x+δ-R 0 ω := by simp [Y,hz]
    have hxy : x+δ-R 0 ω ≤ x+δ := by linarith
    have H := hSlope (x+δ-R 0 ω) (x+δ) ⟨by linarith, hxy.trans hB⟩
      ⟨by linarith,hB⟩ hxy
    have HI : I ω + f (Y 0 ω) ≤ f (x+δ) := by
      rw [HY]
      simpa only [I,sub_sub_cancel] using H
    have HV : V 0 ω ≤ f (Y 0 ω) := by
      by_cases hl : ω ∈ live 0 <;> simp [V,hd0,hl]
    exact (add_le_add le_rfl HV).trans HI
  have hIM : Measurable I := measurable_const.mul (ENNReal.measurable_ofReal.comp (hRg 0))
  have hFin := hStepSum n le_rfl
  have hZ : (∫⁻ ω, I ω ∂P)+(∫⁻ ω, V 0 ω ∂P) ≤ f (x+δ) := by
    rw [← lintegral_add_left hIM]
    exact (lintegral_mono hZero).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  have hID : ∀ ω, rightLimit D 0 ω = R 0 ω := by simp [R,hu0]
  simp_rw [hID]
  change (∫⁻ ω, I ω+∑ i ∈ Finset.range n,C i ω ∂P) ≤ _
  rw [lintegral_add_left hIM, lintegral_finsetSum _ (fun i _ => hCM i)]
  calc
    _ ≤ (∫⁻ ω, I ω ∂P) + ((∑ i ∈ Finset.range n, ∫⁻ ω, C i ω ∂P) +
      ∫⁻ ω, V n ω ∂P) := by gcongr; exact le_self_add
    _ ≤ (∫⁻ ω, I ω ∂P) + ((∫⁻ ω, V 0 ω ∂P) + ∑ i ∈ Finset.range n, e i) :=
      add_le_add le_rfl hFin
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add hZ le_rfl
