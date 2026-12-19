-- Prove2me | solution 1 for RobustTrust.binary_psi_solution_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:45:00.161053+00:00
-- url     : https://prove2.me/submissions/36802c0f-b5a0-452a-b3a5-9308ace78b50

import Mathlib
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2

open MeasureTheory Set intervalIntegral
set_option linter.unusedSectionVars false

namespace RobustTrust
namespace PE

lemma mem0' : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma mem1' : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

section dens
variable {dens : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)

/-- `∫_u^v (x - l) τ(x) dx`. -/
noncomputable def I (dens : ℝ → ℝ) (u v l : ℝ) : ℝ := ∫ x in u..v, (x - l) * dens x

include hd

lemma ii (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => (x - l) * dens x) volume u v :=
  (((continuousOn_id.sub continuousOn_const).mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma id0 {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable dens volume u v :=
  (hd.mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma id1 {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => x * dens x) volume u v :=
  ((continuousOn_id.mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma split (l : ℝ) {u v w : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) : I dens u v l + I dens v w l = I dens u w l :=
  integral_add_adjacent_intervals (ii hd l hu hv) (ii hd l hv hw)

lemma Ieq (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    I dens u v l = (∫ x in u..v, x * dens x) - l * ∫ x in u..v, dens x := by
  unfold I
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (id1 hd hu hv) ((id0 hd hu hv).const_mul l)]
  congr 1; funext x; ring

include hdp

lemma dpos {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
    0 < ∫ x in u..v, dens x :=
  intervalIntegral_pos_of_pos_on (id0 hd hu hv)
    (fun x hx => hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩) huv

lemma dnn {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    0 ≤ ∫ x in u..v, dens x :=
  integral_nonneg huv (fun x hx => (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma mono_l {l l' u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : l ≤ l') : I dens u v l' ≤ I dens u v l :=
  integral_mono_on huv (ii hd l' hu hv) (ii hd l hu hv) (fun x hx =>
    mul_le_mul_of_nonneg_right (by linarith) (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma pos {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v)
    (hl : l ≤ u) : 0 < I dens u v l :=
  intervalIntegral_pos_of_pos_on (ii hd l hu hv) (fun x hx =>
    mul_pos (by linarith [hx.1]) (hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩)) huv

lemma neg {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v)
    (hl : v ≤ l) : I dens u v l < 0 := by
  have : 0 < ∫ x in u..v, -((x - l) * dens x) :=
    intervalIntegral_pos_of_pos_on (ii hd l hu hv).neg (fun x hx => by
      have := hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩
      have : (x - l) * dens x < 0 := mul_neg_of_neg_of_pos (by linarith [hx.2]) this
      linarith) huv
  rw [intervalIntegral.integral_neg] at this
  unfold I; linarith

lemma nonneg {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : l ≤ u) : 0 ≤ I dens u v l :=
  integral_nonneg huv (fun x hx =>
    mul_nonneg (by linarith [hx.1]) (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma nonpos {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : v ≤ l) : I dens u v l ≤ 0 := by
  have : 0 ≤ ∫ x in u..v, -((x - l) * dens x) :=
    integral_nonneg huv (fun x hx => by
      have := (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le
      have : (x - l) * dens x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) this
      linarith)
  rw [intervalIntegral.integral_neg] at this
  unfold I; linarith

end dens

section V
variable {V : ℝ → ℝ} (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)

include hVi

lemma Vi {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable V volume u v :=
  hVi.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hu hv)

lemma xVi {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => x * V x) volume u v :=
  (Vi hVi hu hv).continuousOn_mul continuousOn_id

lemma lVi (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => (x - l) * V x) volume u v :=
  (Vi hVi hu hv).continuousOn_mul (continuousOn_id.sub continuousOn_const)

include hVp

lemma V0pos {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
    0 < ∫ x in u..v, V x :=
  intervalIntegral_pos_of_pos_on (Vi hVi hu hv)
    (fun x hx => hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩) huv

lemma V0nn {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    0 ≤ ∫ x in u..v, V x := by
  rcases huv.eq_or_lt with h | h
  · subst h; simp
  · exact (V0pos hVi hVp hu hv h).le

/-- `∫_u^v x V ≤ h ∫_u^v V` when `v ≤ h`. -/
lemma xV_le {u v h : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) (hh : v ≤ h) :
    (∫ x in u..v, x * V x) ≤ h * ∫ x in u..v, V x := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on_of_le_Ioo huv (xVi hVi hu hv) ((Vi hVi hu hv).const_mul h)
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.2])
      (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩).le)

lemma xV_ge {u v l : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) (hl : l ≤ u) :
    l * (∫ x in u..v, V x) ≤ ∫ x in u..v, x * V x := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on_of_le_Ioo huv ((Vi hVi hu hv).const_mul l) (xVi hVi hu hv)
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.1])
      (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩).le)

lemma xV_gt {u v l : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) (hl : l ≤ u) :
    l * (∫ x in u..v, V x) < ∫ x in u..v, x * V x := by
  have h := intervalIntegral_pos_of_pos_on (lVi hVi l hu hv)
    (fun x hx => mul_pos (by linarith [hx.1]) (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩)) huv
  have e : (∫ x in u..v, (x - l) * V x) = (∫ x in u..v, x * V x) - l * ∫ x in u..v, V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (xVi hVi hu hv) ((Vi hVi hu hv).const_mul l)]
    congr 1; funext x; ring
  linarith

lemma xV_lt {u v h : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) (hh : v ≤ h) :
    (∫ x in u..v, x * V x) < h * ∫ x in u..v, V x := by
  have hpos := intervalIntegral_pos_of_pos_on ((lVi hVi h hu hv).neg)
    (fun x hx => by
      have := mul_neg_of_neg_of_pos (show x - h < 0 by linarith [hx.2])
        (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩)
      simp only [Pi.neg_apply]; linarith) huv
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hpos
  have e : (∫ x in u..v, (x - h) * V x) = (∫ x in u..v, x * V x) - h * ∫ x in u..v, V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (xVi hVi hu hv) ((Vi hVi hu hv).const_mul h)]
    congr 1; funext x; ring
  linarith

lemma cut_eq {l h : ℝ} (hlt : l < h) :
    cutoffB V l h = (∫ x in l..h, x * V x) / (∫ x in l..h, V x) := if_pos hlt

lemma cut_gt {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlt : l < h) :
    l < cutoffB V l h := by
  rw [cut_eq hVi hVp hlt, lt_div_iff₀ (V0pos hVi hVp hl hh hlt)]
  exact xV_gt hVi hVp hl hh hlt le_rfl

lemma cut_lt {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlt : l < h) :
    cutoffB V l h < h := by
  rw [cut_eq hVi hVp hlt, div_lt_iff₀ (V0pos hVi hVp hl hh hlt)]
  exact xV_lt hVi hVp hl hh hlt le_rfl

lemma cut_ge {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) :
    l ≤ cutoffB V l h := by
  rcases hlh.eq_or_lt with e | e
  · subst e; simp [cutoffB]
  · exact (cut_gt hVi hVp hl hh e).le

lemma cut_le {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) :
    cutoffB V l h ≤ h := by
  rcases hlh.eq_or_lt with e | e
  · subst e; simp [cutoffB]
  · exact (cut_lt hVi hVp hl hh e).le

lemma cut_mono_hi {l h h' : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hh' : h' ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) (hhh : h ≤ h') : cutoffB V l h ≤ cutoffB V l h' := by
  rcases hlh.eq_or_lt with e | e
  · subst e
    rw [show cutoffB V l l = l by simp [cutoffB]]
    exact cut_ge hVi hVp hl hh' hhh
  have e' : l < h' := e.trans_le hhh
  rw [cut_eq hVi hVp e, cut_eq hVi hVp e', div_le_div_iff₀ (V0pos hVi hVp hl hh e)
    (V0pos hVi hVp hl hh' e')]
  rw [← integral_add_adjacent_intervals (Vi hVi hl hh) (Vi hVi hh hh'),
    ← integral_add_adjacent_intervals (xVi hVi hl hh) (xVi hVi hh hh')]
  have hI0 := V0pos hVi hVp hl hh e
  have hJ0 := V0nn hVi hVp hh hh' hhh
  have hI1 := xV_le hVi hVp hl hh e.le le_rfl
  have hJ1 := xV_ge hVi hVp hh hh' hhh le_rfl
  set I0 := ∫ x in l..h, V x
  set J0 := ∫ x in h..h', V x
  set I1 := ∫ x in l..h, x * V x
  set J1 := ∫ x in h..h', x * V x
  nlinarith [mul_le_mul_of_nonneg_left hJ1 hI0.le, mul_le_mul_of_nonneg_left hI1 hJ0]

lemma cut_mono_lo {l l' h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hl' : l' ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hll : l ≤ l') (hlh : l' ≤ h) : cutoffB V l h ≤ cutoffB V l' h := by
  rcases hlh.eq_or_lt with e | e
  · subst e
    rw [show cutoffB V l' l' = l' by simp [cutoffB]]
    exact cut_le hVi hVp hl hl' hll
  have e' : l < h := hll.trans_lt e
  rw [cut_eq hVi hVp e, cut_eq hVi hVp e', div_le_div_iff₀ (V0pos hVi hVp hl hh e')
    (V0pos hVi hVp hl' hh e)]
  rw [← integral_add_adjacent_intervals (Vi hVi hl hl') (Vi hVi hl' hh),
    ← integral_add_adjacent_intervals (xVi hVi hl hl') (xVi hVi hl' hh)]
  have hI0 := V0pos hVi hVp hl' hh e
  have hK0 := V0nn hVi hVp hl hl' hll
  have hI1 := xV_ge hVi hVp hl' hh e.le le_rfl
  have hK1 := xV_le hVi hVp hl hl' hll le_rfl
  set I0 := ∫ x in l'..h, V x
  set K0 := ∫ x in l..l', V x
  set I1 := ∫ x in l'..h, x * V x
  set K1 := ∫ x in l..l', x * V x
  nlinarith [mul_le_mul_of_nonneg_left hK1 hI0.le, mul_le_mul_of_nonneg_left hI1 hK0]

end V

section gen

/-- The largest zero of a continuous function that is `≥ 0` at `a` and `≤ 0` at `b`. -/
lemma root_sSup {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    sSup {x | x ∈ Icc a b ∧ 0 ≤ f x} ∈ Icc a b ∧ f (sSup {x | x ∈ Icc a b ∧ 0 ≤ f x}) = 0 := by
  set S := {x | x ∈ Icc a b ∧ 0 ≤ f x}
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hcl : IsClosed S := by
    have : S = Icc a b ∩ f ⁻¹' Ici 0 := by ext x; simp [S]
    rw [this]; exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : sSup S ∈ S := hcl.csSup_mem hne hbdd
  refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
  by_contra hpos
  push Not at hpos
  -- IVT on [sSup S, b]
  have hsub : Icc (sSup S) b ⊆ Icc a b := Icc_subset_Icc_left hmem.1.1
  have hivt := intermediate_value_Icc' hmem.1.2 (hf.mono hsub)
  obtain ⟨r, hr, hr0⟩ := hivt ⟨hb, hpos.le⟩
  have : r ∈ S := ⟨hsub hr, hr0.ge⟩
  have hle := le_csSup hbdd this
  have : r = sSup S := le_antisymm hle hr.1
  rw [this] at hr0; linarith

lemma sSup_anti {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hga : 0 ≤ g a) (hfg : ∀ x ∈ Icc a b, g x ≤ f x) :
    sSup {x | x ∈ Icc a b ∧ 0 ≤ g x} ≤ sSup {x | x ∈ Icc a b ∧ 0 ≤ f x} :=
  csSup_le_csSup ⟨b, fun x hx => hx.1.2⟩ ⟨a, ⟨le_rfl, hab⟩, hga⟩
    (fun x hx => ⟨hx.1, hx.2.trans (hfg x hx.1)⟩)

/-- Tarski's fixed point theorem on a real interval. -/
lemma fixed_point {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hmap : ∀ x ∈ Icc a b, φ x ∈ Icc a b)
    (hmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → φ x ≤ φ y) : ∃ x ∈ Icc a b, φ x = x := by
  set S := {x | x ∈ Icc a b ∧ x ≤ φ x}
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, (hmap a ⟨le_rfl, hab⟩).1⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  set l := sSup S
  have hl : l ∈ Icc a b := ⟨le_csSup_of_le hbdd hne.some_mem hne.some_mem.1.1,
    csSup_le hne fun x hx => hx.1.2⟩
  have h1 : l ≤ φ l := csSup_le hne fun x hx =>
    hx.2.trans (hmono x hx.1 l hl (le_csSup hbdd hx))
  have h2 : φ l ∈ S := ⟨hmap l hl, hmono l hl (φ l) (hmap l hl) h1⟩
  exact ⟨l, hl, le_antisymm (le_csSup hbdd h2) h1⟩

end gen

section cont
variable {V : ℝ → ℝ} (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)

include hVi in
lemma prim_cont (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (fun t => ∫ x in (0:ℝ)..t, f x) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := 1) (f := f)
    (by rw [uIcc_of_le zero_le_one]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hf)
  rwa [uIcc_of_le zero_le_one] at this

include hVi hVp

/-- Off the diagonal, the cutoff is the ratio of primitives. -/
lemma cut_ratio {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlt : l < h) :
    cutoffB V l h = ((∫ x in (0:ℝ)..h, x * V x) - ∫ x in (0:ℝ)..l, x * V x) /
      ((∫ x in (0:ℝ)..h, V x) - ∫ x in (0:ℝ)..l, V x) := by
  rw [cut_eq hVi hVp hlt, ← integral_interval_sub_left (xVi hVi PE.mem0' hh) (xVi hVi PE.mem0' hl),
    ← integral_interval_sub_left (Vi hVi PE.mem0' hh) (Vi hVi PE.mem0' hl)]

end cont

section cont2
variable {V : ℝ → ℝ} (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)
include hVi hVp

lemma ratio_cont {S : Set ℝ} (hS : S ⊆ Icc 0 1) {u v : ℝ → ℝ} (hu : ContinuousOn u S)
    (hv : ContinuousOn v S) (huS : MapsTo u S (Icc 0 1)) (hvS : MapsTo v S (Icc 0 1)) {t : ℝ}
    (ht : t ∈ S) (hlt : u t < v t) :
    ContinuousWithinAt (fun t => ((∫ x in (0:ℝ)..(v t), x * V x) - ∫ x in (0:ℝ)..(u t), x * V x) /
      ((∫ x in (0:ℝ)..(v t), V x) - ∫ x in (0:ℝ)..(u t), V x)) S t := by
  have P1 := prim_cont hVi (fun x => x * V x) (xVi hVi mem0' mem1')
  have P0 := prim_cont hVi V hVi
  refine ContinuousWithinAt.div ?_ ?_ ?_
  · exact ((P1.comp hv hvS).sub (P1.comp hu huS)) t ht
  · exact ((P0.comp hv hvS).sub (P0.comp hu huS)) t ht
  · rw [integral_interval_sub_left (Vi hVi mem0' (hvS ht)) (Vi hVi mem0' (huS ht))]
    exact (V0pos hVi hVp (huS ht) (hvS ht) hlt).ne'

/-- Continuity of the cutoff in its lower argument. -/
lemma cut_cont_lo {h x0 : ℝ} (hx0 : x0 ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc x0 1) :
    ContinuousOn (fun l => cutoffB V l h) (Icc 0 x0) := by
  intro l hl
  have hl1 : l ∈ Icc (0:ℝ) 1 := ⟨hl.1, hl.2.trans hx0.2⟩
  have hh1 : h ∈ Icc (0:ℝ) 1 := ⟨hx0.1.trans hh.1, hh.2⟩
  have hsub : Icc 0 x0 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx0.2
  rcases (hl.2.trans hh.1).lt_or_eq with hlt | heq
  · have hrc := ratio_cont hVi hVp hsub continuousOn_id continuousOn_const
      (fun x hx => hsub hx) (fun _ _ => hh1) hl hlt
    refine hrc.congr_of_eventuallyEq ?_ (cut_ratio hVi hVp hl1 hh1 hlt)
    filter_upwards [inter_mem_nhdsWithin (Icc 0 x0) (Iio_mem_nhds hlt)] with l' hl'
    exact cut_ratio hVi hVp (hsub hl'.1) hh1 hl'.2
  · subst heq
    have hval : cutoffB V l l = l := by simp [cutoffB]
    show Filter.Tendsto (fun l' => cutoffB V l' l) (nhdsWithin l (Icc 0 x0)) (nhds (cutoffB V l l))
    rw [hval]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun l' => l') (h := fun _ => l)
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with l' hl'
      exact cut_ge hVi hVp (hsub hl') hh1 (hl'.2.trans hh.1)
    · filter_upwards [self_mem_nhdsWithin] with l' hl'
      exact cut_le hVi hVp (hsub hl') hh1 (hl'.2.trans hh.1)

/-- Continuity of the cutoff in its upper argument. -/
lemma cut_cont_hi {l x0 : ℝ} (hx0 : x0 ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc 0 x0) :
    ContinuousOn (fun h => cutoffB V l h) (Icc x0 1) := by
  intro h hh
  have hl1 : l ∈ Icc (0:ℝ) 1 := ⟨hl.1, hl.2.trans hx0.2⟩
  have hh1 : h ∈ Icc (0:ℝ) 1 := ⟨hx0.1.trans hh.1, hh.2⟩
  have hsub : Icc x0 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx0.1 le_rfl
  rcases (hl.2.trans hh.1).lt_or_eq with hlt | heq
  · have hrc := ratio_cont hVi hVp hsub continuousOn_const continuousOn_id
      (fun _ _ => hl1) (fun x hx => hsub hx) hh hlt
    refine hrc.congr_of_eventuallyEq ?_ (cut_ratio hVi hVp hl1 hh1 hlt)
    filter_upwards [inter_mem_nhdsWithin (Icc x0 1) (Ioi_mem_nhds hlt)] with h' hh'
    exact cut_ratio hVi hVp hl1 (hsub hh'.1) hh'.2
  · subst heq
    have hval : cutoffB V l l = l := by simp [cutoffB]
    show Filter.Tendsto (fun h' => cutoffB V l h') (nhdsWithin l (Icc x0 1)) (nhds (cutoffB V l l))
    rw [hval]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => l) (h := fun h' => h')
      tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h' hh'
      exact cut_ge hVi hVp hl1 (hsub hh') (hl.2.trans hh'.1)
    · filter_upwards [self_mem_nhdsWithin] with h' hh'
      exact cut_le hVi hVp hl1 (hsub hh') (hl.2.trans hh'.1)

end cont2

/-- `Ψ₁` with the cutoff replaced by a free variable `b`. -/
noncomputable def G (dens : ℝ → ℝ) (α l b : ℝ) : ℝ := α * I dens 0 l l + (1 - α) * I dens b 1 l
/-- `Ψ₂` with the cutoff replaced by a free variable `b`. -/
noncomputable def H (dens : ℝ → ℝ) (α h b : ℝ) : ℝ := α * I dens h 1 h + (1 - α) * I dens 0 b h

section exist
variable {dens V : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)
  (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)

include hd in
lemma I_formula (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    I dens u v l = ((∫ x in (0:ℝ)..v, x * dens x) - ∫ x in (0:ℝ)..u, x * dens x) -
      l * ((∫ x in (0:ℝ)..v, dens x) - ∫ x in (0:ℝ)..u, dens x) := by
  rw [Ieq hd l hu hv, integral_interval_sub_left (id1 hd mem0' hv) (id1 hd mem0' hu),
    integral_interval_sub_left (id0 hd mem0' hv) (id0 hd mem0' hu)]

include hd in
lemma I_cont {S : Set ℝ} {u v l : ℝ → ℝ} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hl : ContinuousOn l S) (huS : MapsTo u S (Icc 0 1)) (hvS : MapsTo v S (Icc 0 1)) :
    ContinuousOn (fun t => I dens (u t) (v t) (l t)) S := by
  have P1 := prim_cont (V := dens) (id0 hd mem0' mem1') (fun x => x * dens x) (id1 hd mem0' mem1')
  have P0 := prim_cont (V := dens) (id0 hd mem0' mem1') dens (id0 hd mem0' mem1')
  have : ContinuousOn (fun t => ((∫ x in (0:ℝ)..(v t), x * dens x) - ∫ x in (0:ℝ)..(u t), x * dens x) -
      l t * ((∫ x in (0:ℝ)..(v t), dens x) - ∫ x in (0:ℝ)..(u t), dens x)) S :=
    ((P1.comp hv hvS).sub (P1.comp hu huS)).sub (hl.mul ((P0.comp hv hvS).sub (P0.comp hu huS)))
  exact this.congr fun t ht => I_formula hd (l t) (huS ht) (hvS ht)

include hd hdp hVi hVp

theorem exists_sol (hd1 : ∫ x in (0:ℝ)..1, dens x = 1) {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ lo hi : ℝ, (lo, hi) ∈ rectD (binPrior dens) ∧ psi1_v2 V dens α lo hi = 0 ∧
      psi2_v2 V dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1 := by
  obtain ⟨hα0, hα1⟩ := hα
  set x0 := binPrior dens with hx0def
  -- the prior
  have hx0pos : 0 < x0 := intervalIntegral_pos_of_pos_on (id1 hd mem0' mem1')
    (fun x hx => mul_pos hx.1 (hdp x ⟨hx.1.le, hx.2.le⟩)) zero_lt_one
  have hIx : I dens 0 1 x0 = 0 := by
    rw [Ieq hd x0 mem0' mem1', hd1]; simp [x0, binPrior]
  have hx0lt : x0 < 1 := by
    have h1 := neg hd hdp mem0' mem1' zero_lt_one (le_refl (1:ℝ))
    rw [Ieq hd 1 mem0' mem1', hd1] at h1
    simp only [x0, binPrior]; linarith
  have hx0m : x0 ∈ Icc (0:ℝ) 1 := ⟨hx0pos.le, hx0lt.le⟩
  have hK := pos hd hdp hx0m mem1' hx0lt le_rfl
  have hsplit := split hd x0 mem0' hx0m mem1'
  rw [hIx] at hsplit
  -- Ψ₁, Ψ₂
  set c : ℝ → ℝ → ℝ := fun l h => cutoffB V l h
  have hcm : ∀ l ∈ Icc 0 x0, ∀ h ∈ Icc x0 1, c l h ∈ Icc l h := fun l hl h hh =>
    ⟨cut_ge hVi hVp ⟨hl.1, hl.2.trans hx0lt.le⟩ ⟨hx0pos.le.trans hh.1, hh.2⟩ (hl.2.trans hh.1),
     cut_le hVi hVp ⟨hl.1, hl.2.trans hx0lt.le⟩ ⟨hx0pos.le.trans hh.1, hh.2⟩ (hl.2.trans hh.1)⟩
  have hc01 : ∀ l ∈ Icc 0 x0, ∀ h ∈ Icc x0 1, c l h ∈ Icc (0:ℝ) 1 := fun l hl h hh =>
    ⟨hl.1.trans (hcm l hl h hh).1, (hcm l hl h hh).2.trans hh.2⟩
  have hl01 : ∀ l ∈ Icc 0 x0, l ∈ Icc (0:ℝ) 1 := fun l hl => ⟨hl.1, hl.2.trans hx0lt.le⟩
  have hh01 : ∀ h ∈ Icc x0 1, h ∈ Icc (0:ℝ) 1 := fun h hh => ⟨hx0pos.le.trans hh.1, hh.2⟩
  set f1 : ℝ → ℝ → ℝ := fun h l => G dens α l (c l h)
  set f2 : ℝ → ℝ → ℝ := fun l h => H dens α h (c l h)
  have hx0I : x0 ∈ Icc 0 x0 := ⟨hx0pos.le, le_rfl⟩
  have hx0J : x0 ∈ Icc x0 1 := ⟨le_rfl, hx0lt.le⟩
  have h0I : (0:ℝ) ∈ Icc 0 x0 := ⟨le_rfl, hx0pos.le⟩
  have h1J : (1:ℝ) ∈ Icc x0 1 := ⟨hx0lt.le, le_rfl⟩
  -- continuity
  have f1c : ∀ h ∈ Icc x0 1, ContinuousOn (f1 h) (Icc 0 x0) := by
    intro h hh
    have hcc := cut_cont_lo hVi hVp hx0m hh
    show ContinuousOn (fun l => α * I dens 0 l l + (1 - α) * I dens (c l h) 1 l) (Icc 0 x0)
    refine (continuousOn_const.mul (I_cont hd continuousOn_const continuousOn_id continuousOn_id
      (fun _ _ => mem0') (fun l hl => hl01 l hl))).add
      (continuousOn_const.mul (I_cont hd hcc continuousOn_const continuousOn_id
      (fun l hl => hc01 l hl h hh) (fun _ _ => mem1')))
  have f2c : ∀ l ∈ Icc 0 x0, ContinuousOn (f2 l) (Icc x0 1) := by
    intro l hl
    have hcc := cut_cont_hi hVi hVp hx0m hl
    show ContinuousOn (fun h => α * I dens h 1 h + (1 - α) * I dens 0 (c l h) h) (Icc x0 1)
    refine (continuousOn_const.mul (I_cont hd continuousOn_id continuousOn_const continuousOn_id
      (fun h hh => hh01 h hh) (fun _ _ => mem1'))).add
      (continuousOn_const.mul (I_cont hd continuousOn_const hcc continuousOn_id
      (fun _ _ => mem0') (fun h hh => hc01 l hl h hh)))
  -- boundary values
  have f1_0 : ∀ h ∈ Icc x0 1, 0 ≤ f1 h 0 := by
    intro h hh
    have h1 := nonneg hd hdp (hc01 0 h0I h hh) mem1' (hc01 0 h0I h hh).2 (hc01 0 h0I h hh).1
    simp only [f1, G, I, intervalIntegral.integral_same, mul_zero, zero_add]
    exact mul_nonneg (by linarith) h1
  have f1_x0 : ∀ h ∈ Icc x0 1, f1 h x0 ≤ 0 := by
    intro h hh
    have hb := hcm x0 hx0I h hh
    have hbm := hc01 x0 hx0I h hh
    have e := split hd x0 hx0m hbm mem1'
    have hnn := nonneg hd hdp hx0m hbm hb.1 le_rfl
    simp only [f1, G]
    nlinarith
  have f2_x0 : ∀ l ∈ Icc 0 x0, 0 ≤ f2 l x0 := by
    intro l hl
    have hb := hcm l hl x0 hx0J
    have hbm := hc01 l hl x0 hx0J
    have e := split hd x0 mem0' hbm hx0m
    have hnp := nonpos hd hdp hbm hx0m hb.2 le_rfl
    simp only [f2, H]
    nlinarith
  have f2_1 : ∀ l ∈ Icc 0 x0, f2 l 1 ≤ 0 := by
    intro l hl
    have hbm := hc01 l hl 1 h1J
    have h1 := nonpos hd hdp mem0' hbm hbm.1 hbm.2
    simp only [f2, H, I, intervalIntegral.integral_same, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
  -- monotonicity
  have f1_anti : ∀ h ∈ Icc x0 1, ∀ h' ∈ Icc x0 1, h ≤ h' → ∀ l ∈ Icc 0 x0, f1 h' l ≤ f1 h l := by
    intro h hh h' hh' hhh l hl
    have hb : c l h ≤ c l h' := cut_mono_hi hVi hVp (hl01 l hl) (hh01 h hh) (hh01 h' hh')
      (hl.2.trans hh.1) hhh
    have e := split hd l (hc01 l hl h hh) (hc01 l hl h' hh') mem1'
    have hnn := nonneg hd hdp (hc01 l hl h hh) (hc01 l hl h' hh') hb (hcm l hl h hh).1
    simp only [f1, G]
    nlinarith
  have f2_anti : ∀ l ∈ Icc 0 x0, ∀ l' ∈ Icc 0 x0, l ≤ l' → ∀ h ∈ Icc x0 1, f2 l' h ≤ f2 l h := by
    intro l hl l' hl' hll h hh
    have hb : c l h ≤ c l' h := cut_mono_lo hVi hVp (hl01 l hl) (hl01 l' hl') (hh01 h hh) hll
      (hl'.2.trans hh.1)
    have e := split hd h mem0' (hc01 l hl h hh) (hc01 l' hl' h hh)
    have hnp := nonpos hd hdp (hc01 l hl h hh) (hc01 l' hl' h hh) hb (hcm l' hl' h hh).2
    simp only [f2, H]
    nlinarith
  -- root maps
  set r1 : ℝ → ℝ := fun h => sSup {l | l ∈ Icc 0 x0 ∧ 0 ≤ f1 h l}
  set r2 : ℝ → ℝ := fun l => sSup {h | h ∈ Icc x0 1 ∧ 0 ≤ f2 l h}
  have r1p : ∀ h ∈ Icc x0 1, r1 h ∈ Icc 0 x0 ∧ f1 h (r1 h) = 0 := fun h hh =>
    root_sSup hx0pos.le (f1c h hh) (f1_0 h hh) (f1_x0 h hh)
  have r2p : ∀ l ∈ Icc 0 x0, r2 l ∈ Icc x0 1 ∧ f2 l (r2 l) = 0 := fun l hl =>
    root_sSup hx0lt.le (f2c l hl) (f2_x0 l hl) (f2_1 l hl)
  have r1_anti : ∀ h ∈ Icc x0 1, ∀ h' ∈ Icc x0 1, h ≤ h' → r1 h' ≤ r1 h := fun h hh h' hh' hhh =>
    sSup_anti hx0pos.le (f1_0 h' hh') (fun l hl => f1_anti h hh h' hh' hhh l hl)
  have r2_anti : ∀ l ∈ Icc 0 x0, ∀ l' ∈ Icc 0 x0, l ≤ l' → r2 l' ≤ r2 l := fun l hl l' hl' hll =>
    sSup_anti hx0lt.le (f2_x0 l' hl') (fun h hh => f2_anti l hl l' hl' hll h hh)
  obtain ⟨lo, hlo, hfix⟩ := fixed_point (φ := fun l => r1 (r2 l)) hx0pos.le
    (fun l hl => (r1p (r2 l) (r2p l hl).1).1)
    (fun l hl l' hl' hll => r1_anti _ (r2p l' hl').1 _ (r2p l hl).1 (r2_anti l hl l' hl' hll))
  have hhi := (r2p lo hlo).1
  have hΨ2 : f2 lo (r2 lo) = 0 := (r2p lo hlo).2
  have hΨ1 : f1 (r2 lo) lo = 0 := by
    have := (r1p (r2 lo) hhi).2
    rwa [hfix] at this
  generalize r2 lo = hi at hhi hΨ2 hΨ1
  have hrect : (lo, hi) ∈ rectD x0 := ⟨hlo, hhi⟩
  -- strictness
  have hlh : lo < hi := by
    rcases (hlo.2.trans hhi.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : lo = x0 := le_antisymm hlo.2 (by rw [h]; exact hhi.1)
      have e2 : hi = x0 := by rw [← h]; exact e1
      have hc : c lo hi = x0 := by simp [c, cutoffB, e1, e2]
      simp only [f1, G] at hΨ1
      rw [hc, e1] at hΨ1
      nlinarith
  have hcl := cut_gt hVi hVp (hl01 lo hlo) (hh01 hi hhi) hlh
  have hch := cut_lt hVi hVp (hl01 lo hlo) (hh01 hi hhi) hlh
  have hcm' := hc01 lo hlo hi hhi
  have hlo0 : 0 < lo := by
    rcases hlo.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : I dens 0 lo lo = 0 := by rw [← h]; simp [I]
      have hp := pos hd hdp hcm' mem1' (by linarith [hhi.2]) hcl.le
      simp only [f1, G] at hΨ1
      rw [h0] at hΨ1
      nlinarith
  have hhi1 : hi < 1 := by
    rcases hhi.2.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : I dens hi 1 hi = 0 := by rw [h]; simp [I]
      have hn := neg hd hdp mem0' hcm' (by linarith [hlo.1]) hch.le
      simp only [f2, H] at hΨ2
      rw [h0] at hΨ2
      nlinarith
  exact ⟨lo, hi, hrect, hΨ1, hΨ2, hlo0, hlh, hhi1⟩

end exist
end PE
end RobustTrust

open RobustTrust RobustTrust.PE in
theorem solution (dens V : ℝ → ℝ) (hd : ContinuousOn dens (Icc 0 1))
    (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) (hd1 : ∫ x in (0 : ℝ)..1, dens x = 1)
    (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x)
    (α : ℝ) (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ lo hi : ℝ, (lo, hi) ∈ rectD (binPrior dens) ∧ psi1_v2 V dens α lo hi = 0 ∧
      psi2_v2 V dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1 :=
  exists_sol hd hdp hVi hVp hd1 hα
