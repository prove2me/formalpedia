-- Prove2me | solution 1 for BBAbelianDecomp.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:28:57.689591+00:00
-- url     : https://prove2.me/submissions/649d2654-15db-4771-b1cb-006bc1de5167

import Mathlib
import Definitions.hex_38.hex_ee.Def_BBAbelianDecomp_Lattice

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open BBAbelianDecomp

namespace L43

section Basic

variable {ι : Type*} [Fintype ι]

lemma pairT_add_left (v w : ι → UnitAddCircle) (t : ι → ℤ) : pairT (v + w) t = pairT v t + pairT w t := by
  unfold pairT; simp [smul_add, Finset.sum_add_distrib]

lemma pairT_neg_left (v : ι → UnitAddCircle) (t : ι → ℤ) : pairT (-v) t = -pairT v t := by
  unfold pairT; simp [smul_neg, Finset.sum_neg_distrib]

lemma pairT_zero_left (t : ι → ℤ) : pairT (0 : ι → UnitAddCircle) t = 0 := by
  unfold pairT; simp

lemma pairT_add_right (v : ι → UnitAddCircle) (t s : ι → ℤ) : pairT v (t + s) = pairT v t + pairT v s := by
  unfold pairT; simp [add_smul, Finset.sum_add_distrib]

lemma pairT_sub_right (v : ι → UnitAddCircle) (t s : ι → ℤ) : pairT v (t - s) = pairT v t - pairT v s := by
  unfold pairT; simp [sub_smul, Finset.sum_sub_distrib]

lemma pairT_nsmul_right (v : ι → UnitAddCircle) (t : ι → ℤ) (r : ℕ) : pairT v (r • t) = r • pairT v t := by
  unfold pairT; rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply]
  rw [smul_assoc]

lemma pairT_coe (y : ι → ℝ) (t : ι → ℤ) :
    pairT (fun i => (y i : UnitAddCircle)) t = ((∑ i, (t i : ℝ) * y i : ℝ) : UnitAddCircle) := by
  unfold pairT
  rw [show ((∑ i, (t i : ℝ) * y i : ℝ) : UnitAddCircle) = ∑ i, (((t i : ℝ) * y i : ℝ) : UnitAddCircle) from
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

lemma coe_eq_zero_iff_int (x : ℝ) : (x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]; simp

lemma sq_le_l2_sq (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ l2 x ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma abs_le_l2 (x : ι → ℝ) (i : ι) : |x i| ≤ l2 x := by
  have h := sq_le_l2_sq x i
  have h0 : 0 ≤ l2 x := Real.sqrt_nonneg _
  exact abs_le_of_sq_le_sq' h h0 |>.2 |> fun h2 => by
    rcases abs_le_of_sq_le_sq' h h0 with ⟨h1, h2⟩
    exact abs_le.mpr ⟨h1, h2⟩

lemma l2_nonneg (x : ι → ℝ) : 0 ≤ l2 x := Real.sqrt_nonneg _

lemma l2_sq (x : ι → ℝ) : l2 x ^ 2 = ∑ i, x i ^ 2 := by
  unfold l2; rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))]

lemma dot_sq_le (a b : ι → ℝ) : (∑ i, a i * b i) ^ 2 ≤ l2 a ^ 2 * l2 b ^ 2 := by
  rw [l2_sq, l2_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma abs_dot_le (a b : ι → ℝ) : |∑ i, a i * b i| ≤ l2 a * l2 b := by
  have h := dot_sq_le a b
  rw [← mul_pow] at h
  exact abs_le_of_sq_le_sq' h (mul_nonneg (l2_nonneg a) (l2_nonneg b)) |> fun ⟨h1, h2⟩ => abs_le.mpr ⟨h1, h2⟩

lemma exists_lift (x : ι → ℝ) (v : ι → UnitAddCircle) (δ : ℝ) (h : distT x v < δ) :
    ∃ y : ι → ℝ, (∀ i, ((y i : ℝ) : UnitAddCircle) = v i) ∧ l2 (x - y) < δ := by
  unfold distT at h
  have hne : {r | ∃ y : ι → ℝ, (∀ i, ((y i : ℝ) : UnitAddCircle) = v i) ∧ r = l2 (x - y)}.Nonempty := by
    choose y hy using fun i => QuotientAddGroup.mk_surjective (v i)
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨y, hy, hr⟩

end Basic

section Part1

variable {m q : ℕ}

lemma l2_sum_sq (f : Fin m ⊕ Fin q → ℝ) : l2 f ^ 2 = (∑ j, f (Sum.inl j) ^ 2) + ∑ i, f (Sum.inr i) ^ 2 := by
  rw [l2_sq, Fintype.sum_sum_type]

theorem part1 (L : AddSubgroup (Fin m → ℤ)) (v : Fin q → Fin m → UnitAddCircle) (hv : ∀ i, v i ∈ dualClasses L)
    (δ : ℝ) (hδ : 0 < δ) (vt : Fin q → Fin m → ℝ) (hdist : ∀ i, distT (vt i) (v i) < δ) (u : Fin m → ℤ) (hu : u ∈ L) :
    ∃ u' ∈ augLattice m q vt δ, firstBlock u' = (fun k => (u k : ℝ)) ∧ l2 u' ≤ Real.sqrt (q + 1) * l2Z u := by
  choose y hy hyd using fun i => exists_lift (vt i) (v i) δ (hdist i)
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = ∑ j, (u j : ℝ) * y i j := by
    intro i
    rw [← coe_eq_zero_iff_int, ← pairT_coe]
    have : (fun j => ((y i j : ℝ) : UnitAddCircle)) = v i := funext (hy i)
    rw [this]
    exact hv i u hu
  choose n hn using hint
  refine ⟨Sum.elim (fun j => (u j : ℝ)) (fun i => δ⁻¹ * (∑ j, vt i j * u j + ((-n i : ℤ) : ℝ))), ⟨u, fun i => -n i, rfl⟩, rfl, ?_⟩
  have hentry : ∀ i, (δ⁻¹ * (∑ j, vt i j * u j + ((-n i : ℤ) : ℝ))) ^ 2 ≤ l2Z u ^ 2 := by
    intro i
    have e : ∑ j, vt i j * u j + ((-n i : ℤ) : ℝ) = ∑ j, (vt i - y i) j * (u j : ℝ) := by
      rw [Int.cast_neg, hn i]
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_congr rfl (fun j _ => mul_comm (u j : ℝ) (y i j))]
    rw [e, mul_pow]
    have h1 := dot_sq_le (vt i - y i) (fun j => (u j : ℝ))
    have h2 : l2 (vt i - y i) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (l2_nonneg _) (hyd i).le 2
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h3 : (δ⁻¹) ^ 2 * δ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow]
    unfold l2Z
    calc (δ⁻¹) ^ 2 * (∑ j, (vt i - y i) j * (u j : ℝ)) ^ 2
        ≤ (δ⁻¹) ^ 2 * (l2 (vt i - y i) ^ 2 * l2 (fun j => (u j : ℝ)) ^ 2) := by gcongr
      _ ≤ (δ⁻¹) ^ 2 * (δ ^ 2 * l2 (fun j => (u j : ℝ)) ^ 2) := by gcongr
      _ = l2 (fun j => (u j : ℝ)) ^ 2 := by rw [← mul_assoc, h3, one_mul]
  have hsq : l2 (Sum.elim (fun j => (u j : ℝ)) (fun i => δ⁻¹ * (∑ j, vt i j * u j + ((-n i : ℤ) : ℝ)))) ^ 2 ≤
      (q + 1) * l2Z u ^ 2 := by
    rw [l2_sum_sq]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ j, ((u j : ℝ)) ^ 2 = l2Z u ^ 2 := by unfold l2Z; rw [l2_sq]
    rw [e1]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hentry i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h0 : 0 ≤ Real.sqrt (q + 1) * l2Z u := mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _)
  rw [← Real.sqrt_sq (l2_nonneg _), ← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

end Part1

section Reduction

variable {m q : ℕ}

def small (ε : ℝ) (θ : UnitAddCircle) : Prop := ∃ s : ℝ, |s| < ε ∧ (s : UnitAddCircle) = θ

lemma l2_inl_le (f : Fin m ⊕ Fin q → ℝ) : l2 (fun j => f (Sum.inl j)) ≤ l2 f := by
  rw [← Real.sqrt_sq (l2_nonneg (fun j => f (Sum.inl j))), ← Real.sqrt_sq (l2_nonneg f)]
  apply Real.sqrt_le_sqrt
  rw [l2_sum_sq, l2_sq]
  have : 0 ≤ ∑ i, f (Sum.inr i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

theorem reduction (L : AddSubgroup (Fin m → ℤ)) (v : Fin q → Fin m → UnitAddCircle)
    (hv : ∀ i, v i ∈ dualClasses L) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 2)
    (hbad : ¬ (∀ δ : ℝ, 0 < δ → ∀ vt : Fin q → Fin m → ℝ, (∀ i k, 0 ≤ vt i k ∧ vt i k < 1) →
            (∀ i, distT (vt i) (v i) < δ) →
            ∀ u' ∈ augLattice m q vt δ, u' ≠ 0 → l2 u' < δ⁻¹ * ε / 2 →
              ∃ u ∈ L, u ≠ 0 ∧ firstBlock u' = (fun k => (u k : ℝ)))) :
    ∃ x : Fin m → ℤ, x ∉ L ∧ ∀ i, small ε (pairT (v i) x) := by
  push_neg at hbad
  obtain ⟨δ, hδ, vt, hvt, hdist, u', hu', hne, hlt, hno⟩ := hbad
  obtain ⟨x, y, rfl⟩ := hu'
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  by_cases hx0 : x = 0
  · exfalso
    subst hx0
    have hy : ∃ i, y i ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hne
      funext k
      rcases k with j | i
      · simp
      · simp [hc i]
    obtain ⟨i, hi⟩ := hy
    have h1 := abs_le_l2 (Sum.elim (fun j => ((0 : Fin m → ℤ) j : ℝ)) (fun i => δ⁻¹ * (∑ j, vt i j * ((0 : Fin m → ℤ) j : ℝ) + y i))) (Sum.inr i)
    have hUi : (Sum.elim (fun j => ((0 : Fin m → ℤ) j : ℝ)) (fun i => δ⁻¹ * (∑ j, vt i j * ((0 : Fin m → ℤ) j : ℝ) + y i))) (Sum.inr i) = δ⁻¹ * (y i : ℝ) := by
      simp
    rw [hUi] at h1
    have h2 : (1 : ℝ) ≤ |(y i : ℝ)| := by
      have : (1 : ℤ) ≤ |y i| := Int.one_le_abs hi
      exact_mod_cast this
    rw [abs_mul, abs_of_pos hδi] at h1
    have h3 : δ⁻¹ ≤ δ⁻¹ * |(y i : ℝ)| := by nlinarith
    have h4 : δ⁻¹ * ε / 2 < δ⁻¹ := by nlinarith
    linarith
  by_cases hxL : x ∈ L
  · exact absurd rfl (hno x hxL hx0)
  refine ⟨x, hxL, fun i => ?_⟩
  obtain ⟨yt, hyt, hytd⟩ := exists_lift (vt i) (v i) δ (hdist i)
  set U := Sum.elim (fun j => (x j : ℝ)) (fun i => δ⁻¹ * (∑ j, vt i j * (x j : ℝ) + y i)) with hU
  refine ⟨∑ j, (x j : ℝ) * yt j + y i, ?_, ?_⟩
  · have hxl : l2 (fun j => (x j : ℝ)) ≤ l2 U := l2_inl_le U
    have hi1 : |δ⁻¹ * (∑ j, vt i j * (x j : ℝ) + y i)| ≤ l2 U := abs_le_l2 U (Sum.inr i)
    rw [abs_mul, abs_of_pos hδi] at hi1
    have hA : |∑ j, vt i j * (x j : ℝ) + y i| < ε / 2 := by
      have : δ⁻¹ * |∑ j, vt i j * (x j : ℝ) + y i| < δ⁻¹ * (ε / 2) := by linarith
      exact lt_of_mul_lt_mul_left this hδi.le
    have hB : |∑ j, (vt i - yt) j * (x j : ℝ)| < ε / 2 := by
      have hcs := abs_dot_le (vt i - yt) (fun j => (x j : ℝ))
      have hd := hytd
      have hxl' : l2 (fun j => (x j : ℝ)) < δ⁻¹ * ε / 2 := lt_of_le_of_lt hxl hlt
      have hp : l2 (vt i - yt) * l2 (fun j => (x j : ℝ)) ≤ δ * l2 (fun j => (x j : ℝ)) :=
        mul_le_mul_of_nonneg_right hd.le (l2_nonneg _)
      have hp2 : δ * l2 (fun j => (x j : ℝ)) < δ * (δ⁻¹ * ε / 2) := mul_lt_mul_of_pos_left hxl' hδ
      have hp3 : δ * (δ⁻¹ * ε / 2) = ε / 2 := by field_simp
      linarith
    have e : ∑ j, (x j : ℝ) * yt j + y i = (∑ j, vt i j * (x j : ℝ) + y i) - ∑ j, (vt i - yt) j * (x j : ℝ) := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl (fun j _ => mul_comm (x j : ℝ) (yt j))]
      ring
    rw [e]
    calc |(∑ j, vt i j * (x j : ℝ) + y i) - ∑ j, (vt i - yt) j * (x j : ℝ)|
        ≤ |∑ j, vt i j * (x j : ℝ) + y i| + |∑ j, (vt i - yt) j * (x j : ℝ)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hA hB
      _ = ε := by ring
  · have hvy : v i = fun j => ((yt j : ℝ) : UnitAddCircle) := funext fun j => (hyt j).symm
    rw [hvy, pairT_coe]
    have : ((∑ j, (x j : ℝ) * yt j + (y i : ℝ) : ℝ) : UnitAddCircle) =
        ((∑ j, (x j : ℝ) * yt j : ℝ) : UnitAddCircle) + (((y i : ℝ) : ℝ) : UnitAddCircle) := rfl
    rw [this]
    have hz : (((y i : ℝ) : ℝ) : UnitAddCircle) = 0 := (coe_eq_zero_iff_int _).mpr ⟨y i, rfl⟩
    rw [hz, add_zero]

end Reduction

section Duality

variable {m : ℕ}

def dualSub (L : AddSubgroup (Fin m → ℤ)) : AddSubgroup (Fin m → UnitAddCircle) where
  carrier := dualClasses L
  add_mem' := by
    intro a b ha hb t ht
    rw [pairT_add_left, ha t ht, hb t ht, add_zero]
  zero_mem' := by
    intro t ht
    exact pairT_zero_left t
  neg_mem' := by
    intro a ha t ht
    rw [pairT_neg_left, ha t ht, neg_zero]

lemma mem_dualSub (L : AddSubgroup (Fin m → ℤ)) (w : Fin m → UnitAddCircle) : w ∈ dualSub L ↔ w ∈ dualClasses L := Iff.rfl

lemma pairT_single (v : Fin m → UnitAddCircle) (j : Fin m) : pairT v (Pi.single j 1) = v j := by
  unfold pairT
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_apply, hk]
  · intro h; exact absurd (Finset.mem_univ j) h

noncomputable def ratToReal : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      intro x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      simp only [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_zsmul, map_one]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples 1) k)

lemma ratToReal_injective : Function.Injective ratToReal := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using QuotientAddGroup.induction_on with
  | H q =>
    have h1 : ratToReal (q : AddCircle (1 : ℚ)) = (((q : ℚ) : ℝ) : UnitAddCircle) := rfl
    rw [h1, coe_eq_zero_iff_int] at ha
    obtain ⟨n, hn⟩ := ha
    have hq : (n : ℚ) = q := by exact_mod_cast hn
    rw [← hq]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩

theorem exists_dual_ne (L : AddSubgroup (Fin m → ℤ)) (x : Fin m → ℤ) (hx : x ∉ L) :
    ∃ w ∈ dualClasses L, pairT w x ≠ 0 := by
  have hc : ((x : (Fin m → ℤ) ⧸ L)) ≠ 0 := by
    intro h; exact hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hc
  let Ψ : (Fin m → ℤ) →+ UnitAddCircle := AddMonoidHom.mk' (fun t => ratToReal (ψ ((t : (Fin m → ℤ) ⧸ L))))
    (by intro a b; rw [QuotientAddGroup.mk_add, map_add, map_add])
  have hΨ : ∀ t, Ψ t = ratToReal (ψ ((t : (Fin m → ℤ) ⧸ L))) := fun t => rfl
  have hpair : ∀ t : Fin m → ℤ, pairT (fun j => Ψ (Pi.single j 1)) t = Ψ t := by
    intro t
    unfold pairT
    conv_rhs => rw [← Finset.univ_sum_single t]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← map_zsmul]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  refine ⟨fun j => Ψ (Pi.single j 1), ?_, ?_⟩
  · intro t ht
    rw [hpair t, hΨ, (QuotientAddGroup.eq_zero_iff t).mpr ht, map_zero, map_zero]
  · rw [hpair x, hΨ]
    intro h
    apply hψ
    exact ratToReal_injective (by rw [h, map_zero])

theorem dualClasses_finite (L : AddSubgroup (Fin m → ℤ)) (hL : L.FiniteIndex) : (dualClasses L).Finite := by
  have hD : 0 < L.index := Nat.pos_of_ne_zero hL.index_ne_zero
  have hmem : ∀ t : Fin m → ℤ, L.index • t ∈ L := by
    intro t
    haveI := hL
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_nsmul]
    show Nat.card ((Fin m → ℤ) ⧸ L) • (t : (Fin m → ℤ) ⧸ L) = 0
    exact card_nsmul_eq_zero'
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin m => {u : UnitAddCircle | L.index • u = 0})
    (fun _ => AddCircle.finite_torsion (p := (1 : ℝ)) hD))
  intro v hv
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro j
  have h := hv _ (hmem (Pi.single j 1))
  rwa [pairT_nsmul_right, pairT_single] at h

end Duality

section Counting

lemma hom_fiber {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [DecidableEq B]
    (χ : A →+ B) (w0 : A) :
    (Finset.univ.filter (fun w => χ w = χ w0)).card = (Finset.univ.filter (fun w => χ w = 0)).card := by
  refine Finset.card_bij' (fun w _ => w - w0) (fun w _ => w + w0) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [map_sub, hw, sub_self]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [map_add, hw, zero_add]
  · intro w _; simp
  · intro w _; simp

lemma hom_count {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [DecidableEq B]
    (χ : A →+ B) (P : B → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w => P (χ w))).card * (Finset.univ.image χ).card =
      ((Finset.univ.image χ).filter P).card * Fintype.card A := by
  set K := (Finset.univ.filter (fun w => χ w = 0)).card with hK
  have hfib : ∀ h ∈ Finset.univ.image χ, (Finset.univ.filter (fun w => χ w = h)).card = K := by
    intro h hh
    obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hh
    exact hom_fiber χ w0
  have h1 : (Finset.univ.filter (fun w => P (χ w))).card = ((Finset.univ.image χ).filter P).card * K := by
    rw [Finset.card_eq_sum_card_fiberwise (f := χ) (t := (Finset.univ.image χ).filter P)]
    · rw [Finset.sum_congr rfl (g := fun _ => K)]
      · rw [Finset.sum_const, smul_eq_mul]
      · intro h hh
        simp only [Finset.mem_filter] at hh
        rw [Finset.filter_filter]
        rw [← hfib h hh.1]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · intro h2; exact ⟨h2 ▸ hh.2, h2⟩
    · intro w hw
      have hw' : P (χ w) := by simpa using hw
      simp only [Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨⟨w, rfl⟩, hw'⟩
  have h2 : Fintype.card A = (Finset.univ.image χ).card * K := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := χ) (t := Finset.univ.image χ)]
    · rw [Finset.sum_congr rfl (g := fun _ => K)]
      · rw [Finset.sum_const, smul_eq_mul]
      · intro h hh
        rw [← hfib h hh]
    · intro w _
      exact Finset.mem_image_of_mem χ (Finset.mem_univ w)
  rw [h1, h2]; ring

lemma image_nsmul_eq_zero {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [DecidableEq B]
    (χ : A →+ B) (h : B) (hh : h ∈ Finset.univ.image χ) : (Finset.univ.image χ).card • h = 0 := by
  obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hh
  have hs : ∑ x ∈ Finset.univ.image χ, (x + χ w0) = ∑ x ∈ Finset.univ.image χ, x := by
    refine Finset.sum_nbij' (fun x => x + χ w0) (fun x => x - χ w0) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨w + w0, Finset.mem_univ _, map_add χ w w0⟩
    · intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨w - w0, Finset.mem_univ _, map_sub χ w w0⟩
    · intro x _; simp
    · intro x _; simp
    · intro x _; rfl
  rw [Finset.sum_add_distrib, Finset.sum_const] at hs
  exact add_eq_left.mp hs

end Counting

section Circle

lemma small_count_le (H : Finset UnitAddCircle) (r : ℕ) (hr : 0 < r) (htor : ∀ h ∈ H, r • h = 0) (ε : ℝ) (hε : 0 < ε)
    [DecidablePred (small ε)] :
    ((H.filter (small ε)).card : ℝ) ≤ 2 * (⌈ε * r⌉₊ : ℝ) - 1 := by
  set K := ⌈ε * r⌉₊ with hK
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : H.filter (small ε) ⊆ (Finset.Ioo (-(K : ℤ)) K).image (fun j : ℤ => (((j : ℝ) / r : ℝ) : UnitAddCircle)) := by
    intro h hh
    rw [Finset.mem_filter] at hh
    obtain ⟨hH, s, hs, rfl⟩ := hh
    have h0 := htor _ hH
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, coe_eq_zero_iff_int] at h0
    obtain ⟨n, hn⟩ := h0
    rw [Finset.mem_image]
    refine ⟨n, ?_, ?_⟩
    · rw [Finset.mem_Ioo]
      have h1 : |(n : ℝ)| < ε * r := by
        rw [hn, abs_mul, abs_of_pos hrpos, mul_comm]
        exact mul_lt_mul_of_pos_right hs hrpos
      have h2 : ε * r ≤ (K : ℝ) := Nat.le_ceil _
      have h3 : |(n : ℝ)| < (K : ℝ) := lt_of_lt_of_le h1 h2
      rw [abs_lt] at h3
      constructor
      · exact_mod_cast h3.1
      · exact_mod_cast h3.2
    · congr 1
      rw [hn]; field_simp
  have hc := Finset.card_le_card hsub
  have hc2 := Finset.card_image_le (s := Finset.Ioo (-(K : ℤ)) K) (f := fun j : ℤ => (((j : ℝ) / r : ℝ) : UnitAddCircle))
  rw [Int.card_Ioo] at hc2
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.one_le_ceil_iff]; positivity
  have : ((K : ℤ) - -(K : ℤ) - 1).toNat = 2 * K - 1 := by omega
  rw [this] at hc2
  have h4 : (H.filter (small ε)).card ≤ 2 * K - 1 := le_trans hc hc2
  have h5 : ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← h5]
  exact_mod_cast h4

lemma small_frac_le_one_div (H : Finset UnitAddCircle) (r : ℕ) (hr : 0 < r) (htor : ∀ h ∈ H, r • h = 0) (ε : ℝ) (hε : 0 < ε)
    [DecidablePred (small ε)] (hsm : ε * r ≤ 1) : ((H.filter (small ε)).card : ℝ) ≤ 1 := by
  have h := small_count_le H r hr htor ε hε
  have hK : ⌈ε * r⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hsm)
  have : (⌈ε * r⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hK
  linarith

lemma small_frac_le_three (H : Finset UnitAddCircle) (r : ℕ) (hr : 0 < r) (htor : ∀ h ∈ H, r • h = 0) (ε : ℝ) (hε : 0 < ε)
    [DecidablePred (small ε)] (hbig : 1 < ε * r) : ((H.filter (small ε)).card : ℝ) ≤ 3 * ε * r := by
  have h := small_count_le H r hr htor ε hε
  have hK : (⌈ε * r⌉₊ : ℝ) < ε * r + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

end Circle

section Torsion

variable {m : ℕ}

theorem torsion_natcard_le (L : AddSubgroup (Fin m → ℤ)) [hL : L.FiniteIndex] (r : ℕ) (hr : 0 < r) :
    Nat.card (AddMonoidHom.mk' (fun x : (Fin m → ℤ) ⧸ L => r • x) (fun a b => smul_add r a b)).ker ≤ r ^ m := by
  let f : ((Fin m → ℤ) ⧸ L) →+ ((Fin m → ℤ) ⧸ L) := AddMonoidHom.mk' (fun x => r • x) (fun a b => smul_add r a b)
  show Nat.card f.ker ≤ r ^ m
  have h1 : Nat.card ((Fin m → ℤ) ⧸ L) = Nat.card f.range * Nat.card f.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  have h2 : Nat.card ((Fin m → ℤ) ⧸ L) = Nat.card f.range * f.range.index := (AddSubgroup.card_mul_index f.range).symm
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have h3 : Nat.card f.ker = f.range.index := by
    have := h1.symm.trans h2
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rw [h3]
  have hsurj : Function.Surjective (QuotientAddGroup.mk' L) := QuotientAddGroup.mk'_surjective L
  rw [← AddSubgroup.index_comap_of_surjective (f := QuotientAddGroup.mk' L) f.range hsurj]
  set S : AddSubgroup (Fin m → ℤ) := AddSubgroup.pi Set.univ (fun _ : Fin m => AddSubgroup.zmultiples (r : ℤ))
  have hS : S ≤ f.range.comap (QuotientAddGroup.mk' L) := by
    intro t ht
    have ht' : ∀ j, (r : ℤ) ∣ t j := by
      intro j
      have := ht j (Set.mem_univ j)
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp this
      exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    refine ⟨QuotientAddGroup.mk' L (fun j => t j / r), ?_⟩
    show r • QuotientAddGroup.mk' L (fun j => t j / r) = QuotientAddGroup.mk' L t
    rw [← map_nsmul]
    congr 1
    funext j
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [mul_comm]
    exact Int.ediv_mul_cancel (ht' j)
  have hSidx : S.index = r ^ m := by
    rw [AddSubgroup.index_pi]
    simp [Int.index_zmultiples]
  have hdvd := AddSubgroup.index_dvd_of_le hS
  rw [hSidx] at hdvd
  exact Nat.le_of_dvd (pow_pos hr m) hdvd

theorem torsion_card_le (L : AddSubgroup (Fin m → ℤ)) [hL : L.FiniteIndex] [Fintype ((Fin m → ℤ) ⧸ L)]
    [DecidableEq ((Fin m → ℤ) ⧸ L)] (r : ℕ) (hr : 0 < r) :
    (Finset.univ.filter (fun c : (Fin m → ℤ) ⧸ L => r • c = 0)).card ≤ r ^ m := by
  have h := torsion_natcard_le L r hr
  have he : (Finset.univ.filter (fun c : (Fin m → ℤ) ⧸ L => r • c = 0)).card =
      Nat.card (AddMonoidHom.mk' (fun x : (Fin m → ℤ) ⧸ L => r • x) (fun a b => smul_add r a b)).ker := by
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [AddMonoidHom.mem_ker]; rfl))
  rw [he]; exact h

end Torsion

section Numeric

lemma inv_four_sum (N : ℕ) : ∑ r ∈ Finset.Icc 2 N, (1 : ℝ) / (r : ℝ) ^ 4 ≤ 17 / 144 := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · rw [Finset.Icc_eq_empty (by omega)]; simp; norm_num
  have key : ∀ n : ℕ, 2 ≤ n → ∑ r ∈ Finset.Icc 2 n, (1 : ℝ) / (r : ℝ) ^ 4 ≤ 1 / 16 + 1 / 18 - 1 / (9 * (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hkey : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / (9 * (n : ℝ)) - 1 / (9 * ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [show 1 / (9 * (n : ℝ)) - 1 / (9 * ((n : ℝ) + 1)) = 1 / (9 * (n : ℝ) * ((n : ℝ) + 1)) by field_simp; ring]
        apply one_div_le_one_div_of_le
        · positivity
        · nlinarith [sq_nonneg ((n : ℝ) - 2), sq_nonneg (n : ℝ)]
      push_cast at hkey ⊢
      linarith
  have := key N hN
  have h0 : 0 ≤ 1 / (9 * (N : ℝ)) := by positivity
  linarith

lemma pow_sum_bound (m q : ℕ) (hq : m + 4 ≤ q) (N : ℕ) :
    ∑ r ∈ Finset.Icc 2 N, (r : ℝ) ^ m * (1 / (r : ℝ)) ^ q ≤ 17 / 9 * (2 : ℝ) ^ (-((q : ℤ) - m)) := by
  set s := q - m with hs
  have hqs : q = m + s := by omega
  have hs4 : 4 ≤ s := by omega
  have h2 : (2 : ℝ) ^ (-((q : ℤ) - m)) = (1 / 2) ^ s := by
    rw [show ((q : ℤ) - m) = (s : ℤ) by omega, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h2]
  have hterm : ∀ r ∈ Finset.Icc 2 N, (r : ℝ) ^ m * (1 / (r : ℝ)) ^ q ≤ (1 / 2) ^ s * (16 * ((1 : ℝ) / (r : ℝ) ^ 4)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.1
    have hrpos : (0 : ℝ) < r := by linarith
    rw [hqs, pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel hrpos.ne', one_pow, one_mul]
    have e : (1 / (r : ℝ)) ^ s = (1 / 2) ^ s * (2 / (r : ℝ)) ^ s := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h01 : 0 ≤ 2 / (r : ℝ) := by positivity
    have h1 : 2 / (r : ℝ) ≤ 1 := by rw [div_le_one hrpos]; exact hr2
    calc (2 / (r : ℝ)) ^ s ≤ (2 / (r : ℝ)) ^ 4 := pow_le_pow_of_le_one h01 h1 hs4
      _ = 16 * (1 / (r : ℝ) ^ 4) := by field_simp; norm_num
  calc ∑ r ∈ Finset.Icc 2 N, (r : ℝ) ^ m * (1 / (r : ℝ)) ^ q
      ≤ ∑ r ∈ Finset.Icc 2 N, (1 / 2) ^ s * (16 * ((1 : ℝ) / (r : ℝ) ^ 4)) := Finset.sum_le_sum hterm
    _ = (1 / 2) ^ s * (16 * ∑ r ∈ Finset.Icc 2 N, (1 : ℝ) / (r : ℝ) ^ 4) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 2) ^ s * (16 * (17 / 144)) := by
        gcongr; exact inv_four_sum N
    _ = 17 / 9 * (1 / 2) ^ s := by ring

end Numeric

section Classes

variable {m : ℕ}

def chi (L : AddSubgroup (Fin m → ℤ)) (x : Fin m → ℤ) : dualSub L →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun w => pairT w.1 x) (fun a b => pairT_add_left a.1 b.1 x)

lemma chi_apply (L : AddSubgroup (Fin m → ℤ)) (x : Fin m → ℤ) (w : dualSub L) : chi L x w = pairT w.1 x := rfl

theorem class_props (L : AddSubgroup (Fin m → ℤ)) [Fintype (dualSub L)] [DecidableEq (dualSub L)]
    (x : Fin m → ℤ) (hx : x ∉ L) :
    2 ≤ (Finset.univ.image (chi L x)).card ∧
      (∀ h ∈ Finset.univ.image (chi L x), (Finset.univ.image (chi L x)).card • h = 0) ∧
      (Finset.univ.image (chi L x)).card • x ∈ L := by
  refine ⟨?_, fun h hh => image_nsmul_eq_zero (chi L x) h hh, ?_⟩
  · obtain ⟨w, hw, hne⟩ := exists_dual_ne L x hx
    rw [Nat.succ_le_iff, Finset.one_lt_card]
    refine ⟨chi L x 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), chi L x ⟨w, hw⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [map_zero, chi_apply]
    exact fun h => hne h.symm
  · by_contra hc
    obtain ⟨w, hw, hne⟩ := exists_dual_ne L _ hc
    apply hne
    rw [pairT_nsmul_right]
    have := image_nsmul_eq_zero (chi L x) (chi L x ⟨w, hw⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [chi_apply] at this
    exact this

theorem class_prob (L : AddSubgroup (Fin m → ℤ)) [Fintype (dualSub L)] [DecidableEq (dualSub L)]
    (x : Fin m → ℤ) (hx : x ∉ L) (ε : ℝ) (hε : 0 < ε) (q : ℕ) [DecidablePred (small ε)] :
    (((Finset.univ.filter (fun w => small ε (chi L x w))).card : ℝ) / (Fintype.card (dualSub L) : ℝ)) ^ q ≤
      (3 * ε) ^ q + (1 / ((Finset.univ.image (chi L x)).card : ℝ)) ^ q := by
  obtain ⟨hr2, htor, -⟩ := class_props L x hx
  set r := (Finset.univ.image (chi L x)).card with hr
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hcnt := hom_count (chi L x) (small ε)
  rw [← hr] at hcnt
  have hA : (0 : ℝ) < Fintype.card (dualSub L) := by exact_mod_cast Fintype.card_pos
  set N := (Finset.univ.filter (fun w => small ε (chi L x w))).card
  set sc := ((Finset.univ.image (chi L x)).filter (small ε)).card with hsc
  have hfrac : (N : ℝ) / (Fintype.card (dualSub L) : ℝ) = (sc : ℝ) / r := by
    rw [div_eq_div_iff hA.ne' hrR.ne']
    exact_mod_cast hcnt
  rw [hfrac]
  have hnn : 0 ≤ (sc : ℝ) / r := by positivity
  rcases lt_or_ge 1 (ε * r) with hbig | hsm
  · have h1 := small_frac_le_three (Finset.univ.image (chi L x)) r hrpos htor ε hε hbig
    have h2 : (sc : ℝ) / r ≤ 3 * ε := by
      rw [div_le_iff₀ hrR]; linarith
    have h3 : ((sc : ℝ) / r) ^ q ≤ (3 * ε) ^ q := pow_le_pow_left₀ hnn h2 q
    have h4 : 0 ≤ (1 / (r : ℝ)) ^ q := by positivity
    linarith
  · have h1 := small_frac_le_one_div (Finset.univ.image (chi L x)) r hrpos htor ε hε hsm
    have h2 : (sc : ℝ) / r ≤ 1 / r := by
      apply div_le_div_of_nonneg_right h1 hrR.le
    have h3 : ((sc : ℝ) / r) ^ q ≤ (1 / (r : ℝ)) ^ q := pow_le_pow_left₀ hnn h2 q
    have h4 : 0 ≤ (3 * ε) ^ q := by positivity
    linarith

end Classes

end L43

open L43 in
theorem solution (m q : ℕ) (L : AddSubgroup (Fin m → ℤ)) (hL : L.FiniteIndex) (hq : m + 4 ≤ q) :
    (∀ v : Fin q → Fin m → UnitAddCircle, (∀ i, v i ∈ dualClasses L) →
      ∀ δ : ℝ, 0 < δ → ∀ vt : Fin q → Fin m → ℝ, (∀ i k, 0 ≤ vt i k ∧ vt i k < 1) →
        (∀ i, distT (vt i) (v i) < δ) →
        ∀ u ∈ L, ∃ u' ∈ augLattice m q vt δ,
          firstBlock u' = (fun k => (u k : ℝ)) ∧ l2 u' ≤ Real.sqrt (q + 1) * l2Z u) ∧
    1 - 6 * (2 : ℝ) ^ (-((q : ℤ) - m)) <
      ({v : Fin q → Fin m → UnitAddCircle | (∀ i, v i ∈ dualClasses L) ∧
          ∀ δ : ℝ, 0 < δ → ∀ vt : Fin q → Fin m → ℝ, (∀ i k, 0 ≤ vt i k ∧ vt i k < 1) →
            (∀ i, distT (vt i) (v i) < δ) →
            ∀ u' ∈ augLattice m q vt δ, u' ≠ 0 → l2 u' < δ⁻¹ * recEps q m L.index / 2 →
              ∃ u ∈ L, u ≠ 0 ∧ firstBlock u' = (fun k => (u k : ℝ))}.ncard : ℝ) /
        ((dualClasses L).ncard : ℝ) ^ q := by
  refine ⟨fun v hv δ hδ vt hvt hdist u hu => part1 L v hv δ hδ vt hdist u hu, ?_⟩
  classical
  haveI := hL
  have hD : 0 < L.index := Nat.pos_of_ne_zero hL.index_ne_zero
  have hDR : (0 : ℝ) < L.index := by exact_mod_cast hD
  set ε := recEps q m L.index with hεdef
  have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - m - 2) * L.index := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - m - 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ L.index := by exact_mod_cast hD
    nlinarith
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ (q - m - 2) * L.index := by linarith
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold recEps; positivity
  have hε13 : ε ≤ 1 / 3 := by
    rw [hεdef]; unfold recEps
    have hnp : -(1 / (q : ℝ)) ≤ 0 := by
      have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      linarith
    have : ((2 : ℝ) ^ (q - m - 2) * L.index) ^ (-(1 / (q : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 hnp
    linarith
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have h3ε : (3 * ε) ^ q = 1 / ((2 : ℝ) ^ (q - m - 2) * L.index) := by
    rw [hεdef]; unfold recEps
    rw [show 3 * (1 / 3 * ((2 : ℝ) ^ (q - m - 2) * L.index) ^ (-(1 / (q : ℝ)))) =
      ((2 : ℝ) ^ (q - m - 2) * L.index) ^ (-(1 / (q : ℝ))) by ring]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    rw [show -(1 / (q : ℝ)) * (q : ℝ) = -1 by field_simp]
    rw [Real.rpow_neg_one, one_div]
  have hfin := dualClasses_finite L hL
  haveI : Finite (dualSub L) := by exact hfin.to_subtype
  letI : Fintype (dualSub L) := Fintype.ofFinite _
  letI : Fintype ((Fin m → ℤ) ⧸ L) := Fintype.ofFinite _
  set AF := hfin.toFinset with hAF
  have hAFmem : ∀ w, w ∈ AF ↔ w ∈ dualClasses L := fun w => hfin.mem_toFinset
  have hAFcard : AF.card = Fintype.card (dualSub L) := by
    rw [← Nat.card_eq_fintype_card]
    show AF.card = Nat.card ↥(dualClasses L)
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hApos : 0 < AF.card := by rw [hAFcard]; exact Fintype.card_pos
  have hAR : (0 : ℝ) < AF.card := by exact_mod_cast hApos
  -- the good predicate
  set G : (Fin q → Fin m → UnitAddCircle) → Prop := fun v => ∀ δ : ℝ, 0 < δ → ∀ vt : Fin q → Fin m → ℝ,
      (∀ i k, 0 ≤ vt i k ∧ vt i k < 1) → (∀ i, distT (vt i) (v i) < δ) →
      ∀ u' ∈ augLattice m q vt δ, u' ≠ 0 → l2 u' < δ⁻¹ * ε / 2 →
        ∃ u ∈ L, u ≠ 0 ∧ firstBlock u' = (fun k => (u k : ℝ)) with hG
  set P := Fintype.piFinset (fun _ : Fin q => AF) with hP
  have hSet : {v : Fin q → Fin m → UnitAddCircle | (∀ i, v i ∈ dualClasses L) ∧ G v} = ↑(P.filter G) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hP, Fintype.mem_piFinset, hAFmem]
  rw [hSet, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hfin]
  rw [← hAF]
  have hPcard : P.card = AF.card ^ q := by
    rw [hP, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) G
  -- the bad set
  set Qnz := Finset.univ.filter (fun c : (Fin m → ℤ) ⧸ L => c ≠ 0) with hQnz
  set Sc : ((Fin m → ℤ) ⧸ L) → Finset (Fin m → UnitAddCircle) :=
    fun c => AF.filter (fun w => small ε (pairT w (Quotient.out c))) with hSc
  have hbadsub : P.filter (fun v => ¬ G v) ⊆ Qnz.biUnion (fun c => Fintype.piFinset (fun _ : Fin q => Sc c)) := by
    intro v hv
    rw [Finset.mem_filter, hP, Fintype.mem_piFinset] at hv
    have hv' : ∀ i, v i ∈ dualClasses L := fun i => (hAFmem _).mp (hv.1 i)
    obtain ⟨x, hxL, hsm⟩ := reduction L v hv' ε hε0 (by linarith) hv.2
    rw [Finset.mem_biUnion]
    refine ⟨(x : (Fin m → ℤ) ⧸ L), ?_, ?_⟩
    · rw [hQnz, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h; exact hxL ((QuotientAddGroup.eq_zero_iff x).mp h)
    · rw [Fintype.mem_piFinset]
      intro i
      rw [hSc, Finset.mem_filter]
      refine ⟨hv.1 i, ?_⟩
      have hrep : ((Quotient.out (x : (Fin m → ℤ) ⧸ L) : Fin m → ℤ) : (Fin m → ℤ) ⧸ L) = (x : (Fin m → ℤ) ⧸ L) :=
        QuotientAddGroup.out_eq' _
      have hdiff : -x + Quotient.out (x : (Fin m → ℤ) ⧸ L) ∈ L := (QuotientAddGroup.eq).mp hrep.symm
      have : pairT (v i) (Quotient.out (x : (Fin m → ℤ) ⧸ L)) = pairT (v i) x := by
        have e : Quotient.out (x : (Fin m → ℤ) ⧸ L) = x + (-x + Quotient.out (x : (Fin m → ℤ) ⧸ L)) := by abel
        rw [e, pairT_add_right, hv' i _ hdiff, add_zero]
      rw [this]; exact hsm i
  have hbadcard : ((P.filter (fun v => ¬ G v)).card : ℝ) ≤ ∑ c ∈ Qnz, ((Sc c).card : ℝ) ^ q := by
    have h1 := Finset.card_le_card hbadsub
    have h2 := Finset.card_biUnion_le (s := Qnz) (t := fun c => Fintype.piFinset (fun _ : Fin q => Sc c))
    have h3 : ∀ c, (Fintype.piFinset (fun _ : Fin q => Sc c)).card = (Sc c).card ^ q := by
      intro c; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [h3] at h2
    exact_mod_cast le_trans h1 h2
  -- per-class bound
  have hconv : ∀ x : Fin m → ℤ, (AF.filter (fun w => small ε (pairT w x))).card =
      (Finset.univ.filter (fun w : dualSub L => small ε (chi L x w))).card := by
    intro x
    refine Finset.card_bij' (fun w hw => (⟨w, (hAFmem w).mp (Finset.mem_filter.mp hw).1⟩ : dualSub L))
      (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w hw
      exact Finset.mem_filter.mpr ⟨(hAFmem w.1).mpr w.2, (Finset.mem_filter.mp hw).2⟩
    · intro w hw; rfl
    · intro w hw; rfl
  set rfun : ((Fin m → ℤ) ⧸ L) → ℕ := fun c => (Finset.univ.image (chi L (Quotient.out c))).card with hrfun
  have hnotL : ∀ c ∈ Qnz, Quotient.out c ∉ L := by
    intro c hc hcL
    rw [hQnz, Finset.mem_filter] at hc
    apply hc.2
    rw [← QuotientAddGroup.out_eq' c]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hcL
  have hclass : ∀ c ∈ Qnz, ((Sc c).card / (AF.card : ℝ)) ^ q ≤ (3 * ε) ^ q + (1 / (rfun c : ℝ)) ^ q := by
    intro c hc
    rw [hSc]
    simp only
    rw [hconv, hAFcard]
    exact class_prob L (Quotient.out c) (hnotL c hc) ε hε0 q
  have hsum1 : ∑ c ∈ Qnz, ((Sc c).card / (AF.card : ℝ)) ^ q ≤ Qnz.card * (3 * ε) ^ q + ∑ c ∈ Qnz, (1 / (rfun c : ℝ)) ^ q := by
    calc ∑ c ∈ Qnz, ((Sc c).card / (AF.card : ℝ)) ^ q ≤ ∑ c ∈ Qnz, ((3 * ε) ^ q + (1 / (rfun c : ℝ)) ^ q) :=
          Finset.sum_le_sum hclass
      _ = Qnz.card * (3 * ε) ^ q + ∑ c ∈ Qnz, (1 / (rfun c : ℝ)) ^ q := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmaps : ∀ c ∈ Qnz, rfun c ∈ Finset.Icc 2 AF.card := by
    intro c hc
    rw [Finset.mem_Icc]
    refine ⟨(class_props L (Quotient.out c) (hnotL c hc)).1, ?_⟩
    rw [hAFcard, hrfun]
    exact le_trans (Finset.card_image_le) (by rw [Finset.card_univ])
  have hsum2 : ∑ c ∈ Qnz, (1 / (rfun c : ℝ)) ^ q ≤ ∑ r ∈ Finset.Icc 2 AF.card, (r : ℝ) ^ m * (1 / (r : ℝ)) ^ q := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro r hr
    have hr2 : 0 < r := by rw [Finset.mem_Icc] at hr; omega
    rw [Finset.sum_congr rfl (g := fun _ => (1 / (r : ℝ)) ^ q)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : Qnz.filter (fun c => rfun c = r) ⊆ Finset.univ.filter (fun c : (Fin m → ℤ) ⧸ L => r • c = 0) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h3 := (class_props L (Quotient.out c) (hnotL c hc.1)).2.2
        have hrc : (Finset.univ.image (chi L (Quotient.out c))).card = r := hc.2
        rw [hrc] at h3
        rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.mk_nsmul]
        exact (QuotientAddGroup.eq_zero_iff _).mpr h3
      have := le_trans (Finset.card_le_card hsub) (torsion_card_le L r hr2)
      exact_mod_cast this
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [hc.2]
  have hnum := pow_sum_bound m q hq AF.card
  have hQcard : (Qnz.card : ℝ) ≤ (L.index : ℝ) - 1 := by
    have h1 : Qnz.card = Fintype.card ((Fin m → ℤ) ⧸ L) - 1 := by
      rw [hQnz, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h2 : Fintype.card ((Fin m → ℤ) ⧸ L) = L.index := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [h1, h2, Nat.cast_sub (by omega)]
    simp
  -- final arithmetic
  set s := q - m with hs
  have hs4 : 4 ≤ s := by omega
  have h2pow : (2 : ℝ) ^ (-((q : ℤ) - m)) = (1 / 2) ^ s := by
    rw [show ((q : ℤ) - m) = (s : ℤ) by omega, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hqm2 : q - m - 2 = s - 2 := by omega
  have h4 : (1 / 2 : ℝ) ^ s = (1 / 4) * (1 / (2 : ℝ) ^ (s - 2)) := by
    rw [show s = 2 + (s - 2) by omega, pow_add]
    simp only [one_div, inv_pow]
    rw [show 2 + (s - 2) - 2 = s - 2 by omega]
    norm_num
  have hlarge : (Qnz.card : ℝ) * (3 * ε) ^ q < 4 * (1 / 2 : ℝ) ^ s := by
    rw [h3ε, hqm2, h4]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (s - 2) := by positivity
    have hQ0 : (0 : ℝ) ≤ Qnz.card := by positivity
    calc (Qnz.card : ℝ) * (1 / ((2 : ℝ) ^ (s - 2) * L.index)) ≤ ((L.index : ℝ) - 1) * (1 / ((2 : ℝ) ^ (s - 2) * L.index)) :=
          mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ < (L.index : ℝ) * (1 / ((2 : ℝ) ^ (s - 2) * L.index)) := by
          apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 4 * (1 / 4 * (1 / (2 : ℝ) ^ (s - 2))) := by field_simp
  have hbadfrac : ((P.filter (fun v => ¬ G v)).card : ℝ) / (AF.card : ℝ) ^ q < 6 * (1 / 2 : ℝ) ^ s := by
    have hApow : (0 : ℝ) < (AF.card : ℝ) ^ q := by positivity
    have e : (∑ c ∈ Qnz, ((Sc c).card : ℝ) ^ q) / (AF.card : ℝ) ^ q = ∑ c ∈ Qnz, ((Sc c).card / (AF.card : ℝ)) ^ q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun c _ => by rw [div_pow])
    calc ((P.filter (fun v => ¬ G v)).card : ℝ) / (AF.card : ℝ) ^ q
        ≤ (∑ c ∈ Qnz, ((Sc c).card : ℝ) ^ q) / (AF.card : ℝ) ^ q := div_le_div_of_nonneg_right hbadcard hApow.le
      _ = ∑ c ∈ Qnz, ((Sc c).card / (AF.card : ℝ)) ^ q := e
      _ ≤ Qnz.card * (3 * ε) ^ q + ∑ c ∈ Qnz, (1 / (rfun c : ℝ)) ^ q := hsum1
      _ < 4 * (1 / 2 : ℝ) ^ s + 17 / 9 * (1 / 2 : ℝ) ^ s := by
          rw [h2pow] at hnum
          linarith
      _ ≤ 6 * (1 / 2 : ℝ) ^ s := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
          linarith
  rw [h2pow]
  have hApow : (0 : ℝ) < (AF.card : ℝ) ^ q := by positivity
  have hgood : ((P.filter G).card : ℝ) = (AF.card : ℝ) ^ q - (P.filter (fun v => ¬ G v)).card := by
    have : ((P.filter G).card : ℝ) + (P.filter (fun v => ¬ G v)).card = (P.card : ℝ) := by exact_mod_cast hsplit
    rw [hPcard] at this
    push_cast at this
    linarith
  rw [hgood, sub_div, div_self hApow.ne']
  linarith
