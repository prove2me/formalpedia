-- Prove2me | solution 1 for RobustTechReg.lemma_14
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T06:58:58.501705+00:00
-- url     : https://prove2.me/submissions/f65b99fb-b396-4d4b-bb6b-a100c06d34cf

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open RobustTechReg

section Counterexample14

private def L01 : TechSpace where
  carrier := {0, 1}
  isCompact := (Set.Finite.insert 0 (Set.finite_singleton 1)).isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  discrete_or_continuous := Or.inl (Set.Finite.insert 0 (Set.finite_singleton 1))

private lemma L01_lvl_eq (x : L01.Lvl) : (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  have hx := x.2
  simp only [L01, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  exact hx

private lemma L01_top : L01.top = 1 := by
  dsimp [TechSpace.top, L01]
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  apply le_antisymm
  · refine csSup_le ⟨0, by simp⟩ ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  · exact le_csSup (Set.Finite.insert 0 (Set.finite_singleton 1)).bddAbove h1

private def lvl0 : L01.Lvl := ⟨0, by simp [L01]⟩
private def lvl1 : L01.Lvl := ⟨1, by simp [L01]⟩

private lemma lvl_cases (x : L01.Lvl) : x = lvl0 ∨ x = lvl1 := by
  rcases L01_lvl_eq x with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

private lemma lvl0_lt_lvl1 : lvl0 < lvl1 := by
  change (0 : ℝ) < 1; norm_num

private lemma lvl_le_lvl1 (x : L01.Lvl) : x ≤ lvl1 := by
  rcases lvl_cases x with rfl | rfl
  · exact lvl0_lt_lvl1.le
  · exact le_rfl

private def v14 : StatePayoff where
  good := id
  bad := fun l => -l

private lemma hv14 : IsPrincipalPayoff v14 where
  good_strictMono := fun _ _ _ _ h => h
  bad_strictAnti := fun _ _ _ _ h => by dsimp [v14]; linarith
  good_C1 := contDiffOn_id
  bad_C1 := contDiffOn_id.neg
  good_zero := rfl
  bad_zero := by dsimp [v14]; ring

private abbrev D14 := Bool × Bool × ℕ
private abbrev Ω14 := D14 × ℝ

private noncomputable def p14_nn (x : D14) : ℝ≥0 :=
  (1 / 2 : ℝ≥0) *
    (if x.1 = x.2.1 then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) *
    (if x.1 then (3 / 4 : ℝ≥0) * (1 / 4 : ℝ≥0) ^ x.2.2
     else (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ x.2.2)

private noncomputable def p14 (x : D14) : ℝ≥0∞ := (p14_nn x : ℝ≥0∞)

private lemma nn_sub_half : (1 : ℝ≥0) - 1 / 2 = 1 / 2 :=
  NNReal.eq (by rw [NNReal.coe_sub (by norm_num)]; push_cast; norm_num)

private lemma nn_sub_quarter : (1 : ℝ≥0) - 1 / 4 = 3 / 4 :=
  NNReal.eq (by
    have hle : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; push_cast; norm_num)

private lemma tsum_half_pow : (∑' n : ℕ, (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) = (2 : ℝ≥0∞) := by
  simp_rw [ENNReal.coe_pow]
  rw [ENNReal.tsum_geometric]
  have h12 : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, nn_sub_half]
  rw [h12, ← ENNReal.coe_inv (by norm_num)]
  norm_num

private lemma tsum_quarter_pow : (∑' n : ℕ, (((1 / 4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) = ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
  simp_rw [ENNReal.coe_pow]
  rw [ENNReal.tsum_geometric]
  have h34 : (1 : ℝ≥0∞) - ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, nn_sub_quarter]
  rw [h34, ← ENNReal.coe_inv (by norm_num)]
  congr 1; apply NNReal.eq; push_cast; norm_num

private lemma tsum_p14_nat (θb x0 : Bool) :
    (∑' n : ℕ, p14 (θb, x0, n)) =
      (((1 / 2 : ℝ≥0) * (if θb = x0 then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  cases θb
  · have hts : (∑' n : ℕ, p14 (false, x0, n)) =
        ∑' n : ℕ, (((1 / 2 : ℝ≥0) * (if false = x0 then (3 / 4 : ℝ≥0) else 1 / 4) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
          (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      refine tsum_congr fun n => ?_
      dsimp [p14, p14_nn]
      simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
      congr 1; apply NNReal.eq; push_cast; ring
    rw [hts, ENNReal.tsum_mul_left, tsum_half_pow]
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul]
    congr 1; apply NNReal.eq; push_cast; ring
  · have hts : (∑' n : ℕ, p14 (true, x0, n)) =
        ∑' n : ℕ, (((1 / 2 : ℝ≥0) * (if true = x0 then (3 / 4 : ℝ≥0) else 1 / 4) * (3 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
          (((1 / 4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      refine tsum_congr fun n => ?_
      dsimp [p14, p14_nn]
      simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
      congr 1; apply NNReal.eq; push_cast; ring
    rw [hts, ENNReal.tsum_mul_left, tsum_quarter_pow, ← ENNReal.coe_mul]
    congr 1; apply NNReal.eq; push_cast; ring

private lemma tsum_p14_θb (θb : Bool) :
    (∑' x : Bool × ℕ, p14 (θb, x)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  change (∑' x : Bool × ℕ, (fun b n => p14 (θb, b, n)) x.1 x.2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_p14_nat]
  rw [tsum_bool]
  cases θb <;>
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add]
    congr 1; apply NNReal.eq; push_cast; norm_num

private lemma tsum_p14_eq_one : (∑' x : D14, p14 x) = 1 := by
  change (∑' x : D14, (fun θb y => p14 (θb, y)) x.1 x.2) = 1
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_p14_θb]
  rw [tsum_bool, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1; apply NNReal.eq; push_cast; norm_num

private noncomputable def pmf14 : PMF D14 :=
  ⟨p14, tsum_p14_eq_one ▸ ENNReal.summable.hasSum⟩

private noncomputable def μD14 : Measure D14 := pmf14.toMeasure
private noncomputable def μUnif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private noncomputable def P14 : Measure Ω14 := μD14.prod μUnif

private lemma isProb_μD14 : IsProbabilityMeasure μD14 :=
  PMF.toMeasure.isProbabilityMeasure pmf14

private lemma isProb_μUnif : IsProbabilityMeasure μUnif := by
  constructor
  rw [μUnif, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma isProb_P14 : IsProbabilityMeasure P14 := by
  have := isProb_μD14
  have := isProb_μUnif
  dsimp [P14]
  infer_instance

private def θ14 (ω : Ω14) : ℝ := if ω.1.1 then 1 else 0

private lemma θ14_meas : Measurable θ14 := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_singleton true).preimage (measurable_fst.comp measurable_fst)

private lemma θ14_binary (ω : Ω14) : θ14 ω = 0 ∨ θ14 ω = 1 := by
  dsimp [θ14]; split_ifs <;> simp

private noncomputable def M14 : Model Ω14 where
  P := P14
  isProb := isProb_P14
  θ := θ14
  θ_meas := θ14_meas
  θ_binary := θ14_binary
  v := v14
  hv := hv14

private lemma P14_prod_univ (s : Set D14) :
    P14 (s ×ˢ Set.univ) = μD14 s := by
  have := isProb_μUnif
  rw [P14, Measure.prod_prod, measure_univ, mul_one]

private lemma μD14_singleton (x : D14) : μD14 {x} = p14 x := by
  rw [μD14, PMF.toMeasure_apply_singleton pmf14 x (measurableSet_singleton x)]
  rfl

private lemma P14_θ_eq (b : Bool) :
    P14 {ω : Ω14 | ω.1.1 = b} = (1 / 2 : ℝ≥0∞) := by
  have heq : {ω : Ω14 | ω.1.1 = b} = ({x : D14 | x.1 = b} : Set D14) ×ˢ Set.univ := by
    ext ⟨⟨θb, x0, n⟩, u⟩; simp
  rw [heq, P14_prod_univ _, μD14, PMF.toMeasure_apply]
  · have hts : (∑' x : D14, {x : D14 | x.1 = b}.indicator pmf14 x) =
        ∑' x : Bool × ℕ, p14 (b, x) := by
      change (∑' x : D14, (fun tb y => {x : D14 | x.1 = b}.indicator pmf14 (tb, y)) x.1 x.2) =
          ∑' x : Bool × ℕ, p14 (b, x)
      rw [ENNReal.tsum_prod', tsum_bool]
      cases b
      · have h1 : (∑' x : Bool × ℕ, ({x : D14 | x.1 = false}.indicator pmf14) (true, x)) = 0 := by
          simp [Set.indicator]
        have h2 : (∑' x : Bool × ℕ, ({x : D14 | x.1 = false}.indicator pmf14) (false, x)) =
            ∑' x : Bool × ℕ, p14 (false, x) := by
          refine tsum_congr fun x => ?_
          change _ = p14 (false, x)
          simp [Set.indicator]; rfl
        rw [h1, h2, add_zero]
      · have h1 : (∑' x : Bool × ℕ, ({x : D14 | x.1 = true}.indicator pmf14) (false, x)) = 0 := by
          simp [Set.indicator]
        have h2 : (∑' x : Bool × ℕ, ({x : D14 | x.1 = true}.indicator pmf14) (true, x)) =
            ∑' x : Bool × ℕ, p14 (true, x) := by
          refine tsum_congr fun x => ?_
          change _ = p14 (true, x)
          simp [Set.indicator]; rfl
        rw [h1, h2, zero_add]
    rw [hts, tsum_p14_θb]
    norm_num
  · exact (measurableSet_singleton b).preimage measurable_fst

private noncomputable def X14 (l : L01.Lvl) (ω : Ω14) : Fin 1 → ℝ :=
  if l = lvl0 then (fun _ => if ω.1.2.1 then 1 else 0)
  else (fun _ => if ω.1.2.1 then (ω.1.2.2 : ℝ) + 1 else -((ω.1.2.2 : ℝ) + 1))

private lemma X14_meas (l : L01.Lvl) : Measurable (X14 l) := by
  by_cases hl : l = lvl0
  · subst hl
    have heq : X14 lvl0 = fun ω _ => if ω.1.2.1 then (1 : ℝ) else 0 := by
      ext ω _; simp [X14]
    rw [heq]
    refine measurable_pi_lambda _ fun _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_snd.comp measurable_fst))
  · have heq : X14 l = fun ω _ => if ω.1.2.1 then (ω.1.2.2 : ℝ) + 1 else -((ω.1.2.2 : ℝ) + 1) := by
      ext ω _; simp [X14, hl]
    rw [heq]
    refine measurable_pi_lambda _ fun _ => ?_
    refine Measurable.ite ?_ ?_ ?_
    · exact (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · exact (measurable_from_top.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).add measurable_const
    · exact ((measurable_from_top.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).add measurable_const).neg

private noncomputable def G14 : Filtration L01.Lvl (inferInstance : MeasurableSpace Ω14) where
  seq l := ⨆ l' : L01.Lvl, ⨆ (_ : l' ≤ l), MeasurableSpace.comap (X14 l') inferInstance
  mono' _ _ hij := iSup_le fun l' => iSup_le fun h => le_iSup₂_of_le l' (h.trans hij) le_rfl
  le' _ := iSup₂_le fun l' _ => (X14_meas l').comap_le

private def x0 (ω : Ω14) : Bool := ω.1.2.1
private def x01 (ω : Ω14) : Bool × ℕ := (ω.1.2.1, ω.1.2.2)

private lemma G14_lvl0_eq : G14 lvl0 = MeasurableSpace.comap x0 ⊤ := by
  have hsup : G14 lvl0 = MeasurableSpace.comap (X14 lvl0) inferInstance := by
    refine le_antisymm ?_ (le_iSup₂_of_le lvl0 le_rfl le_rfl)
    refine iSup₂_le fun l' hl' => ?_
    rcases lvl_cases l' with rfl | rfl
    · exact le_rfl
    · exfalso; exact not_le_of_gt lvl0_lt_lvl1 hl'
  rw [hsup]
  refine le_antisymm ?_ ?_
  · let g0 : Bool → (Fin 1 → ℝ) := fun b _ => if b then 1 else 0
    have hcomp : X14 lvl0 = g0 ∘ x0 := by
      ext ω _; simp only [X14, ↓reduceIte]; rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (fun _ _ => trivial)
  · intro s hs
    rcases hs with ⟨B, _, rfl⟩
    let g0 : Bool → (Fin 1 → ℝ) := fun b _ => if b then 1 else 0
    have hg0_inj : Function.Injective g0 := by
      intro a b hab
      have h0 := congrFun hab 0
      cases a <;> cases b <;> simp [g0] at h0 ⊢
    refine ⟨g0 '' B, ?_, ?_⟩
    · exact Set.Finite.measurableSet (Set.toFinite _)
    · ext ω
      simp only [Set.mem_preimage, Set.mem_image, X14, ↓reduceIte, x0]
      constructor
      · rintro ⟨b, hb, hgb⟩
        have h : g0 b = g0 ω.1.2.1 := hgb
        rw [← hg0_inj h]
        exact hb
      · intro hmem
        exact ⟨ω.1.2.1, hmem, rfl⟩

private lemma G14_lvl1_eq : G14 lvl1 = MeasurableSpace.comap x01 ⊤ := by
  have hnot : lvl1 ≠ lvl0 := lvl0_lt_lvl1.ne'
  let h1 : Bool × ℕ → (Fin 1 → ℝ) := fun p _ =>
    if p.1 then (p.2 : ℝ) + 1 else -((p.2 : ℝ) + 1)
  have hh1_inj : Function.Injective h1 := by
    rintro ⟨b1, n1⟩ ⟨b2, n2⟩ hab
    have hval := congrFun hab 0
    dsimp [h1] at hval
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
    · have : (n1 : ℝ) = n2 := by linarith
      exact Prod.ext rfl (Nat.cast_injective this)
    · exfalso; linarith [show (0 : ℝ) ≤ n1 from Nat.cast_nonneg n1, show (0 : ℝ) ≤ n2 from Nat.cast_nonneg n2]
    · exfalso; linarith [show (0 : ℝ) ≤ n1 from Nat.cast_nonneg n1, show (0 : ℝ) ≤ n2 from Nat.cast_nonneg n2]
    · have : (n1 : ℝ) = n2 := by linarith
      exact Prod.ext rfl (Nat.cast_injective this)
  have hX1 : X14 lvl1 = h1 ∘ x01 := by
    ext ω _; simp [X14, hnot, h1, x01]
  have hX0 : X14 lvl0 = (fun p : Bool × ℕ => fun _ : Fin 1 => if p.1 then (1 : ℝ) else 0) ∘ x01 := by
    ext ω _; simp [X14, x01]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun l' _ => ?_
    rcases lvl_cases l' with rfl | rfl
    · rw [hX0, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (fun _ _ => trivial)
    · rw [hX1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (fun _ _ => trivial)
  · refine le_trans ?_ (le_iSup₂_of_le lvl1 le_rfl le_rfl)
    intro s hs
    rcases hs with ⟨A, _, rfl⟩
    have hunion : x01 ⁻¹' A = ⋃ p : Bool × ℕ, ⋃ (_ : p ∈ A), x01 ⁻¹' {p} := by
      ext ω; simp
    rw [hunion]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => ?_
    refine ⟨{h1 p}, measurableSet_singleton _, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hX1]
    exact hh1_inj.eq_iff

private lemma G14_top : Filtration.top' G14 = G14 lvl1 := by
  refine le_antisymm (iSup_le fun l => ?_) (le_iSup _ lvl1)
  rcases lvl_cases l with rfl | rfl
  · exact G14.mono lvl0_lt_lvl1.le
  · exact le_rfl

private def Atom (b : Bool) (n : ℕ) : Set Ω14 := x01 ⁻¹' {(b, n)}
private def Bset (b : Bool) : Set Ω14 := x0 ⁻¹' {b}

private lemma Atom_meas_lvl1 (b : Bool) (n : ℕ) : MeasurableSet[G14 lvl1] (Atom b n) := by
  rw [G14_lvl1_eq]
  exact ⟨{(b, n)}, trivial, rfl⟩

private lemma Bset_meas_lvl0 (b : Bool) : MeasurableSet[G14 lvl0] (Bset b) := by
  rw [G14_lvl0_eq]
  exact ⟨{b}, trivial, rfl⟩

private noncomputable def q1_nn (b : Bool) (n : ℕ) : ℝ≥0 :=
  (if b then (3 / 4 : ℝ≥0) else 1 / 4) * (3 / 4 : ℝ≥0) * (1 / 4 : ℝ≥0) ^ n

private noncomputable def q0_nn (b : Bool) (n : ℕ) : ℝ≥0 :=
  (if b then (1 / 4 : ℝ≥0) else 3 / 4) * (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n

private noncomputable def q1 (b : Bool) (n : ℕ) : ℝ≥0∞ := (q1_nn b n : ℝ≥0∞)
private noncomputable def q0 (b : Bool) (n : ℕ) : ℝ≥0∞ := (q0_nn b n : ℝ≥0∞)

private lemma q1_pos (b : Bool) (n : ℕ) : 0 < q1 b n := by
  dsimp [q1]
  rw [ENNReal.coe_pos]
  dsimp [q1_nn]
  cases b <;> positivity

private lemma q0_pos (b : Bool) (n : ℕ) : 0 < q0 b n := by
  dsimp [q0]
  rw [ENNReal.coe_pos]
  dsimp [q0_nn]
  cases b <;> positivity

private lemma P14_θ_inter_Atom (θb b : Bool) (n : ℕ) :
    P14 ((θ14 ⁻¹' {if θb then (1 : ℝ) else 0}) ∩ Atom b n) = p14 (θb, b, n) := by
  have heq : (θ14 ⁻¹' {if θb then (1 : ℝ) else 0}) ∩ Atom b n = ({(θb, b, n)} : Set D14) ×ˢ Set.univ := by
    ext ⟨⟨tb, x0b, x1n⟩, u⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, θ14, Atom, x01,
      Set.mem_prod, Set.mem_univ, and_true, Prod.ext_iff]
    cases θb <;> cases tb <;> simp
  rw [heq, P14_prod_univ _, μD14_singleton]

private lemma P14_θ_inter_Bset (θb b : Bool) :
    P14 ((θ14 ⁻¹' {if θb then (1 : ℝ) else 0}) ∩ Bset b) =
      (((1 / 2 : ℝ≥0) * (if θb = b then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  have heq : (θ14 ⁻¹' {if θb then (1 : ℝ) else 0}) ∩ Bset b =
      ({x : D14 | x.1 = θb ∧ x.2.1 = b} : Set D14) ×ˢ Set.univ := by
    ext ⟨⟨tb, x0b, x1n⟩, u⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, θ14, Bset, x0,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_setOf_eq]
    cases θb <;> cases tb <;> simp
  rw [heq, P14_prod_univ _, μD14, PMF.toMeasure_apply]
  · have hts : (∑' x : D14, {x : D14 | x.1 = θb ∧ x.2.1 = b}.indicator pmf14 x) =
        ∑' n : ℕ, p14 (θb, b, n) := by
      change (∑' x : D14, (fun tb y => {x : D14 | x.1 = θb ∧ x.2.1 = b}.indicator pmf14 (tb, y)) x.1 x.2) =
          ∑' n : ℕ, p14 (θb, b, n)
      rw [ENNReal.tsum_prod']
      have hbool1 : ∀ tb, (∑' x : Bool × ℕ, ({x : D14 | x.1 = θb ∧ x.2.1 = b}.indicator pmf14) (tb, x)) =
          if tb = θb then ∑' n : ℕ, p14 (θb, b, n) else 0 := by
        intro tb
        change (∑' x : Bool × ℕ, (fun xb n => ({x : D14 | x.1 = θb ∧ x.2.1 = b}.indicator pmf14) (tb, xb, n)) x.1 x.2) = _
        rw [ENNReal.tsum_prod']
        have hbool2 : ∀ xb, (∑' n : ℕ, ({x : D14 | x.1 = θb ∧ x.2.1 = b}.indicator pmf14) (tb, xb, n)) =
            if tb = θb ∧ xb = b then ∑' n : ℕ, p14 (θb, b, n) else 0 := by
          intro xb
          by_cases hcond : tb = θb ∧ xb = b
          · rw [if_pos hcond]
            refine tsum_congr fun n => ?_
            rcases hcond with ⟨rfl, rfl⟩
            change ({x : D14 | x.1 = tb ∧ x.2.1 = xb}.indicator pmf14) (tb, xb, n) = p14 (tb, xb, n)
            simp [Set.indicator]; rfl
          · rw [if_neg hcond]
            simp [Set.indicator, hcond]
        simp_rw [hbool2]
        rw [tsum_bool]
        cases tb <;> cases θb <;> cases b <;> simp
      simp_rw [hbool1]
      rw [tsum_bool]
      cases θb <;> simp
    rw [hts, tsum_p14_nat]
  · exact ((measurableSet_singleton θb).preimage measurable_fst).inter
      ((measurableSet_singleton b).preimage (measurable_fst.comp measurable_snd))

private lemma P14_θ1_inter_Bset (b : Bool) :
    P14 ((θ14 ⁻¹' {1}) ∩ Bset b) =
      (((1 / 2 : ℝ≥0) * (if b then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  have h := P14_θ_inter_Bset true b
  simp only [↓reduceIte] at h
  rw [h]
  cases b <;> simp

private lemma P14_θ0_inter_Bset (b : Bool) :
    P14 ((θ14 ⁻¹' {0}) ∩ Bset b) =
      (((1 / 2 : ℝ≥0) * (if b then (1 / 4 : ℝ≥0) else (3 / 4 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  have h := P14_θ_inter_Bset false b
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  cases b <;> simp

private lemma P14_Bset (b : Bool) : P14 (Bset b) = (1 / 2 : ℝ≥0∞) := by
  have hpart : Bset b = ((θ14 ⁻¹' {1}) ∩ Bset b) ∪ ((θ14 ⁻¹' {0}) ∩ Bset b) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    rcases θ14_binary ω with h0 | h1
    · constructor
      · intro hb; right; exact ⟨h0, hb⟩
      · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
    · constructor
      · intro hb; left; exact ⟨h1, hb⟩
      · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
  have hdisj : Disjoint ((θ14 ⁻¹' {1}) ∩ Bset b) ((θ14 ⁻¹' {0}) ∩ Bset b) := by
    rw [Set.disjoint_left]
    intro ω h1 h0
    have : (1 : ℝ) = 0 := h1.1.symm.trans h0.1
    norm_num at this
  have hm0 : MeasurableSet ((θ14 ⁻¹' {0}) ∩ Bset b) :=
    ((measurableSet_singleton 0).preimage θ14_meas).inter (G14.le lvl0 _ (Bset_meas_lvl0 b))
  rw [hpart, measure_union hdisj hm0, P14_θ1_inter_Bset b, P14_θ0_inter_Bset b, ← ENNReal.coe_add]
  rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num]
  congr 1; apply NNReal.eq; push_cast; cases b <;> norm_num

private lemma P14_Atom_pos (b : Bool) (n : ℕ) : 0 < P14 (Atom b n) := by
  have hsub : (θ14 ⁻¹' {1}) ∩ Atom b n ⊆ Atom b n := Set.inter_subset_right
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have h := P14_θ_inter_Atom true b n
  simp only [↓reduceIte] at h
  rw [h]
  dsimp [p14]
  rw [ENNReal.coe_pos]
  dsimp [p14_nn]
  cases b <;> positivity

private lemma stateLaw1_Atom (b : Bool) (n : ℕ) :
    M14.stateLaw 1 (Atom b n) = q1 b n := by
  dsimp [Model.stateLaw, M14]
  rw [cond_apply ((measurableSet_singleton 1).preimage θ14_meas)]
  have hθ1 : P14 (θ14 ⁻¹' {1}) = (1 / 2 : ℝ≥0∞) := by
    have heq : θ14 ⁻¹' {1} = {ω : Ω14 | ω.1.1 = true} := by
      ext ⟨⟨tb, _, _⟩, _⟩; cases tb <;> simp [θ14]
    rw [heq, P14_θ_eq true]
  have hA := P14_θ_inter_Atom true b n
  simp only [↓reduceIte] at hA
  rw [hθ1, hA]
  dsimp [p14, p14_nn, q1, q1_nn]
  have hinv : ((1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num)]
    norm_num
  rw [hinv, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  congr 1; apply NNReal.eq; push_cast; cases b <;> simp <;> ring

private lemma stateLaw0_Atom (b : Bool) (n : ℕ) :
    M14.stateLaw 0 (Atom b n) = q0 b n := by
  dsimp [Model.stateLaw, M14]
  rw [cond_apply ((measurableSet_singleton 0).preimage θ14_meas)]
  have hθ0 : P14 (θ14 ⁻¹' {0}) = (1 / 2 : ℝ≥0∞) := by
    have heq : θ14 ⁻¹' {0} = {ω : Ω14 | ω.1.1 = false} := by
      ext ⟨⟨tb, _, _⟩, _⟩; cases tb <;> simp [θ14]
    rw [heq, P14_θ_eq false]
  have hA := P14_θ_inter_Atom false b n
  simp only [Bool.false_eq_true, ↓reduceIte] at hA
  rw [hθ0, hA]
  dsimp [p14, p14_nn, q0, q0_nn]
  have hinv : ((1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num)]
    norm_num
  rw [hinv, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  congr 1; apply NNReal.eq; push_cast; cases b <;> simp <;> ring

private lemma stateLaw_isProb (t : ℝ) (ht : t = 0 ∨ t = 1) :
    IsProbabilityMeasure (M14.stateLaw t) := by
  have := isProb_P14
  dsimp [Model.stateLaw, M14]
  refine cond_isProbabilityMeasure ?_
  rcases ht with rfl | rfl
  · have heq : θ14 ⁻¹' {0} = {ω : Ω14 | ω.1.1 = false} := by
      ext ⟨⟨tb, _, _⟩, _⟩; cases tb <;> simp [θ14]
    rw [heq, P14_θ_eq false]; norm_num
  · have heq : θ14 ⁻¹' {1} = {ω : Ω14 | ω.1.1 = true} := by
      ext ⟨⟨tb, _, _⟩, _⟩; cases tb <;> simp [θ14]
    rw [heq, P14_θ_eq true]; norm_num

private lemma measurable_G14_lvl1_const_on_Atom {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (f : Ω14 → β) (hf : Measurable[G14 lvl1] f)
    (b : Bool) (n : ℕ) (ω₁ ω₂ : Ω14) (h1 : ω₁ ∈ Atom b n) (h2 : ω₂ ∈ Atom b n) :
    f ω₁ = f ω₂ := by
  have hpre : MeasurableSet[G14 lvl1] (f ⁻¹' {f ω₁}) := hf (measurableSet_singleton (f ω₁))
  rw [G14_lvl1_eq] at hpre
  rcases hpre with ⟨A, _, hA⟩
  have hmem1 : ω₁ ∈ x01 ⁻¹' A := hA.symm ▸ rfl
  have hx1 : x01 ω₁ = (b, n) := h1
  have hx2 : x01 ω₂ = (b, n) := h2
  have hmem2 : ω₂ ∈ x01 ⁻¹' A := by
    change x01 ω₂ ∈ A
    rw [hx2, ← hx1]
    exact hmem1
  have hmem2' : ω₂ ∈ f ⁻¹' {f ω₁} := hA ▸ hmem2
  exact hmem2'.symm

private lemma measurable_G14_lvl0_const_on_Bset {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (f : Ω14 → β) (hf : Measurable[G14 lvl0] f)
    (b : Bool) (ω₁ ω₂ : Ω14) (h1 : ω₁ ∈ Bset b) (h2 : ω₂ ∈ Bset b) :
    f ω₁ = f ω₂ := by
  have hpre : MeasurableSet[G14 lvl0] (f ⁻¹' {f ω₁}) := hf (measurableSet_singleton (f ω₁))
  rw [G14_lvl0_eq] at hpre
  rcases hpre with ⟨A, _, hA⟩
  have hmem1 : ω₁ ∈ x0 ⁻¹' A := hA.symm ▸ rfl
  have hx1 : x0 ω₁ = b := h1
  have hx2 : x0 ω₂ = b := h2
  have hmem2 : ω₂ ∈ x0 ⁻¹' A := by
    change x0 ω₂ ∈ A
    rw [hx2, ← hx1]
    exact hmem1
  have hmem2' : ω₂ ∈ f ⁻¹' {f ω₁} := hA ▸ hmem2
  exact hmem2'.symm

private lemma trim_absCont_0_1 :
    (M14.stateLaw 0).trim (G14.le lvl1) ≪ (M14.stateLaw 1).trim (G14.le lvl1) := by
  intro s hs1
  obtain ⟨t, hst, ht_m, ht1⟩ := @exists_measurable_superset_of_null _ (G14 lvl1)
    ((M14.stateLaw 1).trim (G14.le lvl1)) s hs1
  have ht' := ht_m
  rw [G14_lvl1_eq] at ht'
  rcases ht' with ⟨A, _, rfl⟩
  have hA : A = ∅ := by
    by_contra hne
    obtain ⟨⟨b', n'⟩, hmem⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hsub : Atom b' n' ⊆ x01 ⁻¹' A := fun ω hω => by
      change x01 ω ∈ A; rw [show x01 ω = (b', n') from hω]; exact hmem
    have h1' : ((M14.stateLaw 1).trim (G14.le lvl1)) (Atom b' n') = 0 :=
      le_antisymm ((measure_mono hsub).trans ht1.le) bot_le
    rw [trim_measurableSet_eq (G14.le lvl1) (Atom_meas_lvl1 b' n'), stateLaw1_Atom] at h1'
    exact (q1_pos b' n').ne' h1'
  rw [hA, Set.preimage_empty] at hst
  rw [Set.subset_empty_iff.mp hst, measure_empty]

private lemma trim_absCont_1_0 :
    (M14.stateLaw 1).trim (G14.le lvl1) ≪ (M14.stateLaw 0).trim (G14.le lvl1) := by
  intro s hs0
  obtain ⟨t, hst, ht_m, ht0⟩ := @exists_measurable_superset_of_null _ (G14 lvl1)
    ((M14.stateLaw 0).trim (G14.le lvl1)) s hs0
  have ht' := ht_m
  rw [G14_lvl1_eq] at ht'
  rcases ht' with ⟨A, _, rfl⟩
  have hA : A = ∅ := by
    by_contra hne
    obtain ⟨⟨b', n'⟩, hmem⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hsub : Atom b' n' ⊆ x01 ⁻¹' A := fun ω hω => by
      change x01 ω ∈ A; rw [show x01 ω = (b', n') from hω]; exact hmem
    have h0' : ((M14.stateLaw 0).trim (G14.le lvl1)) (Atom b' n') = 0 :=
      le_antisymm ((measure_mono hsub).trans ht0.le) bot_le
    rw [trim_measurableSet_eq (G14.le lvl1) (Atom_meas_lvl1 b' n'), stateLaw0_Atom] at h0'
    exact (q0_pos b' n').ne' h0'
  rw [hA, Set.preimage_empty] at hst
  rw [Set.subset_empty_iff.mp hst, measure_empty]

private lemma rnDeriv_on_Atom (b : Bool) (n : ℕ) :
    ∀ ω ∈ Atom b n,
      ((M14.stateLaw 1).trim (G14.le lvl1)).rnDeriv
        ((M14.stateLaw 0).trim (G14.le lvl1)) ω = q1 b n / q0 b n := by
  have hp0 := stateLaw_isProb 0 (Or.inl rfl)
  have hp1 := stateLaw_isProb 1 (Or.inr rfl)
  let μ₁ := (M14.stateLaw 1).trim (G14.le lvl1)
  let μ₀ := (M14.stateLaw 0).trim (G14.le lvl1)
  haveI : IsProbabilityMeasure μ₁ := ⟨by rw [trim_measurableSet_eq (G14.le lvl1) MeasurableSet.univ, measure_univ]⟩
  haveI : IsProbabilityMeasure μ₀ := ⟨by rw [trim_measurableSet_eq (G14.le lvl1) MeasurableSet.univ, measure_univ]⟩
  let ω₀ : Ω14 := ((true, b, n), 0)
  have hω₀ : ω₀ ∈ Atom b n := rfl
  let c : ℝ≥0∞ := μ₁.rnDeriv μ₀ ω₀
  have hm_rn : Measurable[G14 lvl1] (μ₁.rnDeriv μ₀) := Measure.measurable_rnDeriv μ₁ μ₀
  have hconst : ∀ ω ∈ Atom b n, μ₁.rnDeriv μ₀ ω = c := fun ω hω =>
    measurable_G14_lvl1_const_on_Atom (μ₁.rnDeriv μ₀) hm_rn b n ω ω₀ hω hω₀
  have heq_lint : μ₁ (Atom b n) = c * μ₀ (Atom b n) := by
    calc μ₁ (Atom b n)
        = ∫⁻ ω in Atom b n, μ₁.rnDeriv μ₀ ω ∂μ₀ :=
            (@Measure.setLIntegral_rnDeriv _ (G14 lvl1) μ₁ μ₀ _ _ trim_absCont_1_0 (Atom b n)).symm
      _ = ∫⁻ _ in Atom b n, c ∂μ₀ :=
            @setLIntegral_congr_fun _ (G14 lvl1) μ₀ (μ₁.rnDeriv μ₀) (fun _ => c) (Atom b n)
              (Atom_meas_lvl1 b n) hconst
      _ = c * μ₀ (Atom b n) := @setLIntegral_const _ (G14 lvl1) μ₀ (Atom b n) c
  rw [trim_measurableSet_eq (G14.le lvl1) (Atom_meas_lvl1 b n), stateLaw1_Atom] at heq_lint
  rw [trim_measurableSet_eq (G14.le lvl1) (Atom_meas_lvl1 b n), stateLaw0_Atom] at heq_lint
  have hq0_top : q0 b n ≠ ⊤ := by dsimp [q0]; exact ENNReal.coe_ne_top
  have hc : c = q1 b n / q0 b n := by
    rw [heq_lint, ENNReal.mul_div_cancel_right (q0_pos b n).ne' hq0_top]
  intro ω hω
  rw [hconst ω hω, hc]

private lemma q1_div_q0_le (b : Bool) (n : ℕ) :
    q1 b n / q0 b n ≤ ENNReal.ofReal ((9 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  dsimp [q1, q0, q1_nn, q0_nn]
  simp_rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : ((((1 / 4 : ℝ≥0) * (3 / 4) * (1 / 4) ^ n : ℝ≥0) : ℝ≥0∞)) /
        ((((3 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞)) =
        (((1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      have hne : (((3 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        rw [ENNReal.coe_ne_zero]; positivity
      have htop : (((3 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      rw [eq_comm, ENNReal.eq_div_iff hne htop, ← ENNReal.coe_mul]
      congr 1; apply NNReal.eq; push_cast
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n]; ring
    rw [hnn, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    gcongr
    norm_num
  · simp only [↓reduceIte]
    have hnn : ((((3 / 4 : ℝ≥0) * (3 / 4) * (1 / 4) ^ n : ℝ≥0) : ℝ≥0∞)) /
        ((((1 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞)) =
        (((9 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      have hne : (((1 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        rw [ENNReal.coe_ne_zero]; positivity
      have htop : (((1 / 4 : ℝ≥0) * (1 / 2) * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      rw [eq_comm, ENNReal.eq_div_iff hne htop, ← ENNReal.coe_mul]
      congr 1; apply NNReal.eq; push_cast
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n]; ring
    rw [hnn, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact le_rfl

private noncomputable def S14 : Setting M14 L01 where
  G := G14
  G_rc := by
    intro l
    refine iInf_le_of_le (1 / 2 : ℝ) (iInf_le_of_le (by norm_num) ?_)
    refine iSup₂_le fun l' hl' => ?_
    rcases lvl_cases l with rfl | rfl <;> rcases lvl_cases l' with rfl | rfl
    · exact le_rfl
    · exfalso
      have hlt : (1 : ℝ) < (0 : ℝ) + 1 / 2 := hl'.2
      norm_num at hlt
    · exfalso
      exact not_le_of_gt lvl0_lt_lvl1 hl'.1
    · exact le_rfl
  signal := by
    refine ⟨1, X14, X14_meas, fun ω l => ?_, fun _ => rfl⟩
    have hnhds : 𝓝[Set.Ici l] l = pure l := by
      refine le_antisymm ?_ (pure_le_nhdsWithin (Set.mem_Ici.mpr le_rfl))
      intro s hs
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Subtype.val ⁻¹' Metric.ball (l : ℝ) (1 / 2), ?_, ?_⟩
      · exact continuous_subtype_val.continuousAt (Metric.ball_mem_nhds (l : ℝ) (by norm_num))
      · intro l' ⟨hball, hge⟩
        have hlt : |(l' : ℝ) - (l : ℝ)| < 1 / 2 := hball
        have heq : l' = l := by
          rcases lvl_cases l with rfl | rfl <;> rcases lvl_cases l' with rfl | rfl
          · rfl
          · exfalso; change |(1 : ℝ) - 0| < 1 / 2 at hlt; norm_num at hlt
          · exfalso; change |(0 : ℝ) - 1| < 1 / 2 at hlt; norm_num at hlt
          · rfl
        rw [heq]
        exact hs
    rw [ContinuousWithinAt, hnhds]
    exact tendsto_pure_nhds _ _
  absCont := by
    intro _ _
    dsimp [M14]
    constructor
    · intro s hs1
      obtain ⟨t, hst, ht_m, ht1⟩ := @exists_measurable_superset_of_null _ (Filtration.top' G14)
        ((M14.stateLaw 1).trim (Filtration.top'_le G14)) s hs1
      have ht_m1 : MeasurableSet[G14 lvl1] t := G14_top ▸ ht_m
      have ht1' : ((M14.stateLaw 1).trim (G14.le lvl1)) t = 0 := by
        rwa [trim_measurableSet_eq (G14.le lvl1) ht_m1,
            ← trim_measurableSet_eq (Filtration.top'_le G14) ht_m]
      have ht0' : ((M14.stateLaw 0).trim (G14.le lvl1)) t = 0 := trim_absCont_0_1 ht1'
      have ht0 : ((M14.stateLaw 0).trim (Filtration.top'_le G14)) t = 0 := by
        rwa [trim_measurableSet_eq (Filtration.top'_le G14) ht_m,
            ← trim_measurableSet_eq (G14.le lvl1) ht_m1]
      exact le_antisymm ((measure_mono hst).trans ht0.le) bot_le
    · intro s hs0
      obtain ⟨t, hst, ht_m, ht0⟩ := @exists_measurable_superset_of_null _ (Filtration.top' G14)
        ((M14.stateLaw 0).trim (Filtration.top'_le G14)) s hs0
      have ht_m1 : MeasurableSet[G14 lvl1] t := G14_top ▸ ht_m
      have ht0' : ((M14.stateLaw 0).trim (G14.le lvl1)) t = 0 := by
        rwa [trim_measurableSet_eq (G14.le lvl1) ht_m1,
            ← trim_measurableSet_eq (Filtration.top'_le G14) ht_m]
      have ht1' : ((M14.stateLaw 1).trim (G14.le lvl1)) t = 0 := trim_absCont_1_0 ht0'
      have ht1 : ((M14.stateLaw 1).trim (Filtration.top'_le G14)) t = 0 := by
        rwa [trim_measurableSet_eq (Filtration.top'_le G14) ht_m,
            ← trim_measurableSet_eq (G14.le lvl1) ht_m1]
      exact le_antisymm ((measure_mono hst).trans ht1.le) bot_le
  adverse := by
    intro _ _ _ K _ l l' hlt
    have hl0 : l = lvl0 := by
      rcases lvl_cases l with rfl | rfl
      · rfl
      · exfalso; exact not_lt_of_ge (lvl_le_lvl1 l') hlt
    have hl1 : l' = lvl1 := by
      rcases lvl_cases l' with rfl | rfl
      · exfalso; rw [hl0] at hlt; exact lt_irrefl _ hlt
      · rfl
    subst hl0; subst hl1
    have hpow : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < Real.exp (-K) / (9 / 2) :=
      exists_pow_lt_of_lt_one (div_pos (Real.exp_pos (-K)) (by norm_num)) (by norm_num)
    obtain ⟨N, hN⟩ := hpow
    have hN_mul : (9 / 2 : ℝ) * (1 / 2 : ℝ) ^ N < Real.exp (-K) := by linarith
    let E : Set Ω14 := {ω'' | ((M14.stateLaw 1).trim (G14.le lvl1)).rnDeriv
      ((M14.stateLaw 0).trim (G14.le lvl1)) ω'' < ENNReal.ofReal (Real.exp (-K))}
    have hE_meas_lvl1 : MeasurableSet[G14 lvl1] E :=
      (Measure.measurable_rnDeriv _ _) measurableSet_Iio
    have hE_meas : MeasurableSet E := G14.le lvl1 _ hE_meas_lvl1
    have hAtom_sub_E : ∀ b : Bool, Atom b N ⊆ E := by
      intro b ω hω
      dsimp [E]
      rw [rnDeriv_on_Atom b N ω hω]
      exact lt_of_le_of_lt (q1_div_q0_le b N) (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-K)) |>.mpr hN_mul)
    haveI : IsProbabilityMeasure M14.P := isProb_P14
    haveI : IsProbabilityMeasure P14 := isProb_P14
    let f : Ω14 → ℝ := E.indicator (fun _ => (1 : ℝ))
    let CE : Ω14 → ℝ := M14.P[f | G14 lvl0]
    have hf_int : Integrable f M14.P := (integrable_const (1 : ℝ)).indicator hE_meas
    have hCE_meas : Measurable[G14 lvl0] CE := stronglyMeasurable_condExp.measurable
    have hpos_all : ∀ ω : Ω14, 0 < CE ω := by
      intro ω
      let b : Bool := x0 ω
      have hωB : ω ∈ Bset b := rfl
      have hconst : ∀ ω' ∈ Bset b, CE ω' = CE ω := fun ω' hω' =>
        measurable_G14_lvl0_const_on_Bset CE hCE_meas b ω' ω hω' hωB
      have hint_eq : ∫ ω' in Bset b, CE ω' ∂M14.P = ∫ ω' in Bset b, f ω' ∂M14.P :=
        setIntegral_condExp (G14.le lvl0) hf_int (Bset_meas_lvl0 b)
      have hlhs : ∫ ω' in Bset b, CE ω' ∂M14.P = CE ω * (M14.P (Bset b)).toReal := by
        rw [setIntegral_congr_fun (G14.le lvl0 _ (Bset_meas_lvl0 b)) hconst]
        simp [Measure.real, mul_comm]
      have hAtom_sub_B : Atom b N ⊆ Bset b := fun ω' hω' => by
        change x0 ω' = b
        have h' : (ω'.1.2.1, ω'.1.2.2) = (b, N) := hω'
        exact (Prod.ext_iff.mp h').1
      have hrhs : (M14.P (Atom b N)).toReal ≤ ∫ ω' in Bset b, f ω' ∂M14.P := by
        calc (M14.P (Atom b N)).toReal
            = ∫ _ in Atom b N, (1 : ℝ) ∂M14.P := by simp [Measure.real]
          _ = ∫ ω' in Atom b N, f ω' ∂M14.P := by
              refine setIntegral_congr_fun (G14.le lvl1 _ (Atom_meas_lvl1 b N)) fun ω' hω' => ?_
              simp [f, Set.indicator_of_mem (hAtom_sub_E b hω')]
          _ ≤ ∫ ω' in Bset b, f ω' ∂M14.P := by
              refine setIntegral_mono_set hf_int.integrableOn ?_ hAtom_sub_B.eventuallyLE
              exact ae_of_all _ fun ω' => Set.indicator_nonneg (fun _ _ => by norm_num) _
      have hpos_atom : 0 < (M14.P (Atom b N)).toReal := by
        change 0 < (P14 (Atom b N)).toReal
        exact ENNReal.toReal_pos (P14_Atom_pos b N).ne' (measure_ne_top P14 _)
      have hmul_pos : 0 < CE ω * (M14.P (Bset b)).toReal := by
        rw [← hlhs, hint_eq]
        exact lt_of_lt_of_le hpos_atom hrhs
      exact pos_of_mul_pos_left hmul_pos ENNReal.toReal_nonneg
    exact ae_of_all _ hpos_all
  rich := by
    have := isProb_P14
    have := isProb_μD14
    have := isProb_μUnif
    refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
    · dsimp [M14, P14]
      rw [Measure.map_snd_prod]
      change μD14 Set.univ • μUnif = μUnif
      rw [measure_univ, one_smul]
    · have hle_θ : MeasurableSpace.comap M14.θ inferInstance ≤
          MeasurableSpace.comap (Prod.fst : Ω14 → D14) inferInstance := by
        let fθ : D14 → ℝ := fun d => if d.1 then 1 else 0
        have hcomp : M14.θ = fθ ∘ Prod.fst := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (fun s _ => (Set.to_countable _).measurableSet)
      have hle_top : Filtration.top' G14 ≤
          MeasurableSpace.comap (Prod.fst : Ω14 → D14) inferInstance := by
        rw [G14_top, G14_lvl1_eq]
        let fx : D14 → Bool × ℕ := fun d => (d.2.1, d.2.2)
        have hcomp : x01 = fx ∘ Prod.fst := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (fun s _ => (Set.to_countable _).measurableSet)
      rw [Indep_iff]
      intro s t hs ht
      rcases hs with ⟨A, hA, rfl⟩
      rcases (sup_le hle_θ hle_top) t ht with ⟨B, hB, rfl⟩
      change P14 ((Prod.snd ⁻¹' A) ∩ (Prod.fst ⁻¹' B)) = P14 (Prod.snd ⁻¹' A) * P14 (Prod.fst ⁻¹' B)
      have h1 : (Prod.snd ⁻¹' A) ∩ (Prod.fst ⁻¹' B) = B ×ˢ A := by
        ext ⟨d, u⟩; simp [and_comm]
      have h2 : (Prod.snd ⁻¹' A : Set Ω14) = Set.univ ×ˢ A := by
        ext ⟨d, u⟩; simp
      have h3 : (Prod.fst ⁻¹' B : Set Ω14) = B ×ˢ Set.univ := by
        ext ⟨d, u⟩; simp
      rw [h1, h2, h3, P14, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp only [measure_univ, one_mul, mul_comm]

private lemma stopSigma_le {L : TechSpace} {Ω : Type*} [m0 : MeasurableSpace Ω]
    (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 :=
  MeasurableSpace.generateFrom_le fun s hs => Filtration.top'_le F s hs.1

private lemma payVal_formula (ℓ' : Ω14 → L01.Lvl) (hℓ' : IsStopLevel G14 ℓ') :
    payVal M14 G14 M14.v ℓ' =
      2 * (∫ ω in {ω | ℓ' ω = lvl1}, M14.θ ω ∂M14.P) -
        (M14.P {ω | ℓ' ω = lvl1}).toReal := by
  have := isProb_P14
  let A₁ : Set Ω14 := {ω | ℓ' ω = lvl1}
  have hA_eq : A₁ = {ω | ℓ' ω ≤ lvl0}ᶜ := by
    ext ω
    rcases lvl_cases (ℓ' ω) with h | h <;> simp [A₁, h, lvl0_lt_lvl1, lvl0_lt_lvl1.ne, not_le_of_gt]
  have hA_G0 : MeasurableSet[G14 lvl0] A₁ := by
    rw [hA_eq]
    refine MeasurableSet.compl ?_
    have hm := hℓ' lvl0
    have heq : {ω | ((ℓ' ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl0} = {ω | ℓ' ω ≤ lvl0} := by
      ext ω; simp [WithTop.coe_le_coe]
    rwa [heq] at hm
  have hA_stop : MeasurableSet[stopSigma G14 ℓ'] A₁ := by
    refine MeasurableSpace.measurableSet_generateFrom ⟨?_, fun i => ?_⟩
    · exact le_iSup G14 lvl0 _ hA_G0
    · rcases lvl_cases i with rfl | rfl
      · have heq : A₁ ∩ {ω | ℓ' ω ≤ lvl0} = ∅ := by
          ext ω; simp [hA_eq]
        rw [heq]; exact @MeasurableSet.empty _ (G14 lvl0)
      · have heq : A₁ ∩ {ω | ℓ' ω ≤ lvl1} = A₁ := by
          ext ω; simp [lvl_le_lvl1]
        rw [heq]; exact G14.mono lvl0_lt_lvl1.le _ hA_G0
  have hA_meas : MeasurableSet A₁ := G14.le lvl0 _ hA_G0
  have hind_eq : (fun ω => M14.v.ind (belief M14 G14 ℓ' ω) (ℓ' ω)) =
      A₁.indicator (fun ω => 2 * M14.P[M14.θ | stopSigma G14 ℓ'] ω - 1) := by
    ext ω
    by_cases hmem : ω ∈ A₁
    · rw [Set.indicator_of_mem hmem]
      have h1 : ℓ' ω = lvl1 := hmem
      dsimp [StatePayoff.ind, M14, v14, belief]
      rw [h1]
      change P14[θ14 | stopSigma G14 ℓ'] ω * (1 : ℝ) +
          (1 - P14[θ14 | stopSigma G14 ℓ'] ω) * (-1 : ℝ) =
        2 * P14[θ14 | stopSigma G14 ℓ'] ω - 1
      ring
    · rw [Set.indicator_of_notMem hmem]
      have h0 : ℓ' ω = lvl0 := by
        rcases lvl_cases (ℓ' ω) with h | h
        · exact h
        · exact absurd h hmem
      dsimp [StatePayoff.ind, M14, v14]
      rw [h0]
      change _ * (0 : ℝ) + _ * -(0 : ℝ) = 0
      ring
  haveI : IsProbabilityMeasure M14.P := isProb_P14
  haveI : IsFiniteMeasure (M14.P.trim (stopSigma_le G14 ℓ')) :=
    isFiniteMeasure_trim (stopSigma_le G14 ℓ')
  have hint_ce : Integrable (M14.P[M14.θ | stopSigma G14 ℓ']) M14.P := integrable_condExp
  have hint_θ : Integrable M14.θ M14.P := by
    refine Integrable.of_bound M14.θ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rcases θ14_binary ω with h0 | h1
    · change |θ14 ω| ≤ 1; simp [h0]
    · change |θ14 ω| ≤ 1; simp [h1]
  have hce : ∫ ω in A₁, M14.P[M14.θ | stopSigma G14 ℓ'] ω ∂M14.P =
      ∫ ω in A₁, M14.θ ω ∂M14.P :=
    setIntegral_condExp (stopSigma_le G14 ℓ') hint_θ hA_stop
  dsimp [payVal]
  rw [hind_eq, integral_indicator hA_meas]
  rw [integral_sub (hint_ce.integrableOn.const_mul 2) (integrableOn_const (hs := measure_ne_top M14.P A₁))]
  rw [integral_const_mul, hce, setIntegral_const]
  simp [Measure.real, smul_eq_mul, A₁]

private lemma payVal_on_Bset_vals (A : Set Ω14) (hA : MeasurableSet[G14 lvl0] A) :
    (2 * (∫ ω in A, M14.θ ω ∂M14.P) - (M14.P A).toReal ≤ 1 / 4) ∧
      ((1 / 4 ≤ 2 * (∫ ω in A, M14.θ ω ∂M14.P) - (M14.P A).toReal) → A = Bset true) := by
  haveI : IsProbabilityMeasure M14.P := isProb_P14
  rw [G14_lvl0_eq] at hA
  rcases hA with ⟨B, _, rfl⟩
  have hθ_int_eq : ∀ b : Bool, ∫ ω in Bset b, M14.θ ω ∂M14.P = (P14 ((θ14 ⁻¹' {1}) ∩ Bset b)).toReal := by
    intro b
    have heq_ind : (fun ω => M14.θ ω) = (θ14 ⁻¹' {1}).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      rcases θ14_binary ω with h0 | h1
      · change θ14 ω = _
        have hnot : ω ∉ θ14 ⁻¹' {1} := by simp [h0]
        rw [Set.indicator_of_notMem hnot, h0]
      · change θ14 ω = _
        have hmem : ω ∈ θ14 ⁻¹' {1} := h1
        rw [Set.indicator_of_mem hmem, h1]
    rw [heq_ind, setIntegral_indicator ((measurableSet_singleton 1).preimage θ14_meas)]
    rw [Set.inter_comm, setIntegral_const]
    simp [Measure.real]; rfl
  have hval_T : 2 * (∫ ω in Bset true, M14.θ ω ∂M14.P) - (M14.P (Bset true)).toReal = 1 / 4 := by
    rw [hθ_int_eq true]
    change 2 * (P14 ((θ14 ⁻¹' {1}) ∩ Bset true)).toReal - (P14 (Bset true)).toReal = 1 / 4
    rw [P14_θ1_inter_Bset true, P14_Bset true]
    norm_num
  have hval_F : 2 * (∫ ω in Bset false, M14.θ ω ∂M14.P) - (M14.P (Bset false)).toReal = -1 / 4 := by
    rw [hθ_int_eq false]
    change 2 * (P14 ((θ14 ⁻¹' {1}) ∩ Bset false)).toReal - (P14 (Bset false)).toReal = -1 / 4
    rw [P14_θ1_inter_Bset false, P14_Bset false]
    norm_num
  by_cases hT : true ∈ B <;> by_cases hF : false ∈ B
  · have hB : B = Set.univ := by ext b; cases b <;> simp [hT, hF]
    rw [hB, Set.preimage_univ]
    have hpart : (Set.univ : Set Ω14) = Bset true ∪ Bset false := by
      ext ω; cases x0 ω <;> simp [Bset]
    have hdisj : Disjoint (Bset true) (Bset false) := by
      rw [Set.disjoint_left]; intro ω h1 h0; exact Bool.noConfusion (h1.symm.trans h0)
    have hint_θ : Integrable M14.θ M14.P := by
      refine Integrable.of_bound M14.θ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      rcases θ14_binary ω with h0 | h1
      · change |θ14 ω| ≤ 1; simp [h0]
      · change |θ14 ω| ≤ 1; simp [h1]
    have hsplit : ∫ ω in (Set.univ : Set Ω14), M14.θ ω ∂M14.P =
        (∫ ω in Bset true, M14.θ ω ∂M14.P) + (∫ ω in Bset false, M14.θ ω ∂M14.P) := by
      rw [hpart]
      exact setIntegral_union hdisj (G14.le lvl0 _ (Bset_meas_lvl0 false)) hint_θ.integrableOn hint_θ.integrableOn
    have hm_split : (M14.P (Set.univ : Set Ω14)).toReal =
        (M14.P (Bset true)).toReal + (M14.P (Bset false)).toReal := by
      rw [hpart, measure_union hdisj (G14.le lvl0 _ (Bset_meas_lvl0 false)), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hzero : 2 * (∫ ω in (Set.univ : Set Ω14), M14.θ ω ∂M14.P) - (M14.P Set.univ).toReal = 0 := by
      rw [hsplit, hm_split]; linarith [hval_T, hval_F]
    rw [hzero]
    exact ⟨by norm_num, fun h => by norm_num at h⟩
  · have hB : B = {true} := by ext b; cases b <;> simp [hT, hF]
    rw [hB, show x0 ⁻¹' {true} = Bset true from rfl, hval_T]
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hB : B = {false} := by ext b; cases b <;> simp [hT, hF]
    rw [hB, show x0 ⁻¹' {false} = Bset false from rfl, hval_F]
    exact ⟨by norm_num, fun h => by norm_num at h⟩
  · have hB : B = ∅ := by ext b; cases b <;> simp [hT, hF]
    rw [hB, Set.preimage_empty]
    simp only [setIntegral_empty, mul_zero, measure_empty, ENNReal.toReal_zero, sub_self]
    exact ⟨by norm_num, fun h => by norm_num at h⟩

private def ℓbar14 (ω : Ω14) : L01.Lvl := if ω.1.2.1 then lvl1 else lvl0

private lemma isStop_const (c : L01.Lvl) : IsStopLevel G14 (fun _ => c) := by
  intro i
  by_cases hi : c ≤ i
  · have heq : {ω : Ω14 | ((c : L01.Lvl) : WithTop L01.Lvl) ≤ i} = Set.univ := by
      ext ω; simp [WithTop.coe_le_coe, hi]
    exact heq.symm ▸ @MeasurableSet.univ _ (G14 i)
  · have heq : {ω : Ω14 | ((c : L01.Lvl) : WithTop L01.Lvl) ≤ i} = ∅ := by
      ext ω; simp [WithTop.coe_le_coe, hi]
    exact heq.symm ▸ @MeasurableSet.empty _ (G14 i)

private lemma isStop_ℓbar14 : IsStopLevel G14 ℓbar14 := by
  intro i
  rcases lvl_cases i with rfl | rfl
  · have heq : {ω : Ω14 | ((ℓbar14 ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl0} = Bset false := by
      ext ω
      simp only [Set.mem_setOf_eq, WithTop.coe_le_coe, ℓbar14, Bset, x0, Set.mem_preimage,
        Set.mem_singleton_iff]
      cases ω.1.2.1 <;> simp [lvl0_lt_lvl1, not_le_of_gt]
    rw [heq]; exact Bset_meas_lvl0 false
  · have heq : {ω : Ω14 | ((ℓbar14 ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl1} = Set.univ := by
      ext ω; simp [WithTop.coe_le_coe, lvl_le_lvl1]
    rw [heq]; exact @MeasurableSet.univ _ (G14 lvl1)

private lemma isLBar14 : IsLBar S14 ℓbar14 := by
  haveI : IsProbabilityMeasure M14.P := isProb_P14
  have hbar_set : {ω : Ω14 | ℓbar14 ω = lvl1} = Bset true := by
    ext ω
    simp only [Set.mem_setOf_eq, ℓbar14, Bset, x0, Set.mem_preimage, Set.mem_singleton_iff]
    cases ω.1.2.1 <;> simp [lvl0_lt_lvl1.ne]
  have hbar_val : payVal M14 G14 M14.v ℓbar14 = 1 / 4 := by
    rw [payVal_formula ℓbar14 isStop_ℓbar14, hbar_set]
    have hθ_int : ∫ ω in Bset true, M14.θ ω ∂M14.P = (P14 ((θ14 ⁻¹' {1}) ∩ Bset true)).toReal := by
      have heq_ind : (fun ω => M14.θ ω) = (θ14 ⁻¹' {1}).indicator (fun _ => (1 : ℝ)) := by
        ext ω
        rcases θ14_binary ω with h0 | h1
        · change θ14 ω = _
          have hnot : ω ∉ θ14 ⁻¹' {1} := by simp [h0]
          rw [Set.indicator_of_notMem hnot, h0]
        · change θ14 ω = _
          have hmem : ω ∈ θ14 ⁻¹' {1} := h1
          rw [Set.indicator_of_mem hmem, h1]
      rw [heq_ind, setIntegral_indicator ((measurableSet_singleton 1).preimage θ14_meas)]
      rw [Set.inter_comm, setIntegral_const]
      simp [Measure.real]; rfl
    rw [hθ_int]
    change 2 * (P14 ((θ14 ⁻¹' {1}) ∩ Bset true)).toReal - (P14 (Bset true)).toReal = 1 / 4
    rw [P14_θ1_inter_Bset true, P14_Bset true]
    norm_num
  have hA_meas : ∀ ℓ' : Ω14 → L01.Lvl, IsStopLevel G14 ℓ' →
      MeasurableSet[G14 lvl0] {ω | ℓ' ω = lvl1} := by
    intro ℓ' hℓ'
    have hA_eq : {ω | ℓ' ω = lvl1} = {ω | ℓ' ω ≤ lvl0}ᶜ := by
      ext ω; rcases lvl_cases (ℓ' ω) with h | h <;> simp [h, lvl0_lt_lvl1, lvl0_lt_lvl1.ne, not_le_of_gt]
    rw [hA_eq]
    refine MeasurableSet.compl ?_
    have hm := hℓ' lvl0
    have heq : {ω | ((ℓ' ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl0} = {ω | ℓ' ω ≤ lvl0} := by
      ext ω; simp [WithTop.coe_le_coe]
    rwa [heq] at hm
  constructor
  · refine ⟨isStop_ℓbar14, fun ℓ' hℓ' => ?_⟩
    change payVal M14 G14 M14.v ℓ' ≤ payVal M14 G14 M14.v ℓbar14
    rw [payVal_formula ℓ' hℓ', hbar_val]
    exact (payVal_on_Bset_vals _ (hA_meas ℓ' hℓ')).1
  · intro ℓ' hℓ'
    have hle := hℓ'.2 ℓbar14 isStop_ℓbar14
    change payVal M14 G14 M14.v ℓbar14 ≤ payVal M14 G14 M14.v ℓ' at hle
    rw [hbar_val, payVal_formula ℓ' hℓ'.1] at hle
    have hA_eq := (payVal_on_Bset_vals _ (hA_meas ℓ' hℓ'.1)).2 hle
    refine ae_of_all _ fun ω => ?_
    by_cases h1 : ℓ' ω = lvl1
    · have hmem : ω ∈ Bset true := hA_eq ▸ h1
      have hbar1 : ℓbar14 ω = lvl1 := by change ω ∈ {ω | ℓbar14 ω = lvl1}; rw [hbar_set]; exact hmem
      rw [h1, hbar1]
    · have h0 : ℓ' ω = lvl0 := by
        rcases lvl_cases (ℓ' ω) with h | h
        · exact h
        · exact absurd h h1
      rw [h0]
      rcases lvl_cases (ℓbar14 ω) with h | h
      · rw [h]
      · rw [h]; exact lvl0_lt_lvl1.le

end Counterexample14

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (hcase : 0 < M.P {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) (ℓ : Ω → L.Lvl)
    (hℓ : IsStopLevel S.G ℓ) (hlt : ∀ ω, ((ℓ ω : L.Lvl) : ℝ) < L.top),
    ∀ᵐ ω ∂M.P, 0 < (M.P[({ω' | ((ℓbar ω' : L.Lvl) : ℝ) < L.top} : Set Ω).indicator (fun _ => (1 : ℝ)) |
      stopSigma S.G ℓ]) ω) := by
  intro h
  have : IsProbabilityMeasure M14.P := isProb_P14
  have hlt_set : {ω : Ω14 | ((ℓbar14 ω : L01.Lvl) : ℝ) < L01.top} = Bset false := by
    ext ω
    rw [L01_top]
    simp only [Set.mem_setOf_eq, ℓbar14, Bset, x0, lvl0, lvl1, Set.mem_preimage, Set.mem_singleton_iff]
    cases ω.1.2.1 <;> simp <;> norm_num
  have hcase : 0 < M14.P {ω | ((ℓbar14 ω : L01.Lvl) : ℝ) < L01.top} := by
    rw [hlt_set]
    change 0 < P14 (Bset false)
    rw [P14_Bset false]
    norm_num
  have hlt0 : ∀ ω : Ω14, ((lvl0 : L01.Lvl) : ℝ) < L01.top := fun _ => by
    rw [L01_top]; change (0 : ℝ) < 1; norm_num
  have hae := @h Ω14 inferInstance M14 L01 S14 ℓbar14 isLBar14 hcase (fun _ => lvl0)
    (isStop_const lvl0) hlt0
  let CE := M14.P[({ω' : Ω14 | ((ℓbar14 ω' : L01.Lvl) : ℝ) < L01.top} : Set Ω14).indicator (fun _ => (1 : ℝ)) |
    stopSigma S14.G (fun _ => lvl0)]
  have hB_stop : MeasurableSet[stopSigma S14.G (fun _ => lvl0)] (Bset true) := by
    refine MeasurableSpace.measurableSet_generateFrom ⟨?_, fun i => ?_⟩
    · exact le_iSup G14 lvl0 _ (Bset_meas_lvl0 true)
    · have heq : Bset true ∩ {ω : Ω14 | lvl0 ≤ i} = Bset true := by
        ext ω; simp [show lvl0 ≤ i from by rcases lvl_cases i with rfl | rfl <;> simp [lvl0_lt_lvl1.le]]
      rw [heq]
      rcases lvl_cases i with rfl | rfl
      · exact Bset_meas_lvl0 true
      · exact G14.mono lvl0_lt_lvl1.le _ (Bset_meas_lvl0 true)
  have hB_meas : MeasurableSet (Bset true) := G14.le lvl0 _ (Bset_meas_lvl0 true)
  have hlt_meas : MeasurableSet {ω' : Ω14 | ((ℓbar14 ω' : L01.Lvl) : ℝ) < L01.top} := by
    rw [hlt_set]; exact G14.le lvl0 _ (Bset_meas_lvl0 false)
  have hint_ce : ∫ ω in Bset true, CE ω ∂M14.P = 0 := by
    rw [setIntegral_condExp (stopSigma_le S14.G _) ((integrable_const (1 : ℝ)).indicator hlt_meas) hB_stop]
    rw [hlt_set]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
    have hnot : ω ∉ Bset false := fun hf => Bool.noConfusion (hω.symm.trans hf)
    simp [Set.indicator_of_notMem hnot]
  have hae_res : ∀ᵐ ω ∂(M14.P.restrict (Bset true)), 0 < CE ω :=
    ae_restrict_of_ae hae
  have hpos_int : 0 < ∫ ω in Bset true, CE ω ∂M14.P := by
    have hint_on : Integrable CE (M14.P.restrict (Bset true)) := integrable_condExp.integrableOn
    rw [integral_pos_iff_support_of_nonneg_ae (hae_res.mono fun _ h => h.le) hint_on]
    have hsupp : Function.support CE =ᵐ[M14.P.restrict (Bset true)] Set.univ := by
      filter_upwards [hae_res] with ω hω
      exact propext ⟨fun _ => trivial, fun _ => hω.ne'⟩
    rw [measure_congr hsupp, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change 0 < P14 (Bset true)
    rw [P14_Bset true]
    norm_num
  linarith