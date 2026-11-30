-- Prove2me | solution 1 for FoundationsML.MultiClass.true_label_rademacher_le_proj1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:26:44.037368+00:00
-- url     : https://prove2.me/submissions/979da74a-f55f-4e44-8ef9-c3ab6b598a6f

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction
import Definitions.hex_73.hex_16.Def_FoundationsML_MultiClass_MaxFamily

open FoundationsML.MultiClass

namespace TLab

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

noncomputable def rs {m : ℕ} (σ : Fin m → Bool) (v : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, sg (σ i) * v i

noncomputable def radI {α : Type*} {m : ℕ} (H : Set α) (v : α → Fin m → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((fun h => rs σ (v h)) '' H)

def flp {m : ℕ} (t : Fin m → Bool) (σ : Fin m → Bool) : Fin m → Bool := fun i => xor (t i) (σ i)

def flipE {m : ℕ} (t : Fin m → Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := flp t
  invFun := flp t
  left_inv σ := by funext i; simp only [flp]; cases t i <;> cases σ i <;> rfl
  right_inv σ := by funext i; simp only [flp]; cases t i <;> cases σ i <;> rfl

lemma flipE_apply {m : ℕ} (t σ : Fin m → Bool) (i : Fin m) :
    (flipE t) σ i = xor (t i) (σ i) := rfl

lemma sg_xor (b s : Bool) : sg (xor b s) = (if b then -1 else 1) * sg s := by
  cases b <;> cases s <;> simp [sg]

def Bdd {α : Type*} {m : ℕ} (H : Set α) (v : α → Fin m → ℝ) : Prop :=
  ∃ C, ∀ h ∈ H, ∀ i, |v h i| ≤ C

lemma bdd_rs {α : Type*} {m : ℕ} {H : Set α} {v : α → Fin m → ℝ} (hb : Bdd H v)
    (σ : Fin m → Bool) : BddAbove ((fun h => rs σ (v h)) '' H) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  unfold rs
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have := hC h hh i
  have h1 := le_abs_self (v h i)
  have h2 := neg_abs_le (v h i)
  unfold sg
  split_ifs <;> linarith

lemma sSup_le_of {α : Type*} {H : Set α} (hne : H.Nonempty) (f : α → ℝ) (B : ℝ)
    (hB : ∀ h ∈ H, f h ≤ B) : sSup (f '' H) ≤ B :=
  csSup_le (hne.image f) (by rintro _ ⟨h, hh, rfl⟩; exact hB h hh)

lemma le_sSup_of {α : Type*} {H : Set α} {f : α → ℝ} (hbdd : BddAbove (f '' H)) {h : α}
    (hh : h ∈ H) : f h ≤ sSup (f '' H) :=
  le_csSup hbdd ⟨h, hh, rfl⟩

lemma sum_sg (m : ℕ) (i : Fin m) : ∑ σ : Fin m → Bool, sg (σ i) = 0 := by
  have h := Equiv.sum_comp (flipE (fun j => decide (j = i))) (fun σ => sg (σ i))
  have h2 : ∀ σ : Fin m → Bool, sg ((flipE (fun j => decide (j = i))) σ i) = - sg (σ i) := by
    intro σ; rw [flipE_apply, sg_xor]; simp
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

lemma sum_rs (m : ℕ) (d : Fin m → ℝ) : ∑ σ : Fin m → Bool, rs σ d = 0 := by
  unfold rs
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ i : Fin m, ∑ σ : Fin m → Bool, sg (σ i) * d i = 0 := by
    intro i; rw [← Finset.sum_mul, sum_sg, zero_mul]
  simp [this]

lemma rs_sub {m : ℕ} (σ : Fin m → Bool) (v w : Fin m → ℝ) :
    rs σ (fun i => v i - w i) = rs σ v + rs (flipE (fun _ => true) σ) w := by
  unfold rs
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [flipE_apply, sg_xor]
  simp only [if_true]
  ring

lemma rs_sum {m : ℕ} {ι : Type*} [Fintype ι] (σ : Fin m → Bool) (w : ι → Fin m → ℝ) :
    rs σ (fun i => ∑ y, w y i) = ∑ y, rs σ (w y) := by
  unfold rs
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

lemma rs_add {m : ℕ} (σ : Fin m → Bool) (v d : Fin m → ℝ) :
    rs σ (fun i => v i + d i) = rs σ v + rs σ d := by
  unfold rs
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma radI_congr {α : Type*} {m : ℕ} {H : Set α} {v w : α → Fin m → ℝ}
    (hvw : ∀ h ∈ H, v h = w h) : radI H v = radI H w := by
  unfold radI
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Set.image_congr (fun h hh => by rw [hvw h hh])]

lemma radI_sub {α : Type*} {m : ℕ} {H : Set α} (hne : H.Nonempty) (v w : α → Fin m → ℝ)
    (hv : Bdd H v) (hw : Bdd H w) :
    radI H (fun h i => v h i - w h i) ≤ radI H v + radI H w := by
  unfold radI
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have key : ∀ σ : Fin m → Bool, sSup ((fun h => rs σ (fun i => v h i - w h i)) '' H) ≤
      sSup ((fun h => rs σ (v h)) '' H) +
        sSup ((fun h => rs ((flipE (fun _ => true)) σ) (w h)) '' H) := by
    intro σ
    apply sSup_le_of hne
    intro h hh
    rw [rs_sub]
    exact add_le_add (le_sSup_of (bdd_rs hv σ) hh) (le_sSup_of (bdd_rs hw _) hh)
  calc _ ≤ ∑ σ : Fin m → Bool, (sSup ((fun h => rs σ (v h)) '' H) +
        sSup ((fun h => rs ((flipE (fun _ => true)) σ) (w h)) '' H)) :=
        Finset.sum_le_sum (fun σ _ => key σ)
    _ = _ := by
        rw [Finset.sum_add_distrib,
          Equiv.sum_comp (flipE (fun _ => true)) (fun σ => sSup ((fun h => rs σ (w h)) '' H))]

lemma radI_sum {α : Type*} {m : ℕ} {ι : Type*} [Fintype ι] {H : Set α} (hne : H.Nonempty)
    (w : ι → α → Fin m → ℝ) (hw : ∀ y, Bdd H (w y)) :
    radI H (fun h i => ∑ y, w y h i) ≤ ∑ y, radI H (w y) := by
  unfold radI
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro σ _
  apply sSup_le_of hne
  intro h hh
  rw [rs_sum]
  apply Finset.sum_le_sum
  intro y _
  exact le_sSup_of (bdd_rs (hw y) σ) hh

lemma radI_mask {α : Type*} {m : ℕ} {H : Set α} (hne : H.Nonempty) (t : Fin m → Bool)
    (v : α → Fin m → ℝ) (hv : Bdd H v) :
    radI H (fun h i => (if t i then (1 : ℝ) else 0) * v h i) ≤ radI H v := by
  unfold radI
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have pt : ∀ (σ : Fin m → Bool) (u : Fin m → ℝ),
      rs σ (fun i => (if t i then (1 : ℝ) else 0) * u i) =
        (1 / 2) * rs ((flipE (fun i => !t i)) σ) u + (1 / 2) * rs σ u := by
    intro σ u
    unfold rs
    have : ∀ i, sg (σ i) * ((if t i then (1 : ℝ) else 0) * u i) =
        (1 / 2) * (sg ((flipE (fun i => !t i)) σ i) * u i) + (1 / 2) * (sg (σ i) * u i) := by
      intro i
      rw [flipE_apply, sg_xor]
      cases t i <;> cases σ i <;> simp [sg] <;> ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  have key : ∀ σ : Fin m → Bool,
      sSup ((fun h => rs σ (fun i => (if t i then (1 : ℝ) else 0) * v h i)) '' H) ≤
      (1 / 2) * sSup ((fun h => rs ((flipE (fun i => !t i)) σ) (v h)) '' H) +
        (1 / 2) * sSup ((fun h => rs σ (v h)) '' H) := by
    intro σ
    apply sSup_le_of hne
    intro h hh
    rw [pt]
    have a1 := le_sSup_of (bdd_rs hv ((flipE (fun i => !t i)) σ)) hh
    have a2 := le_sSup_of (bdd_rs hv σ) hh
    linarith
  calc _ ≤ ∑ σ : Fin m → Bool,
        ((1 / 2) * sSup ((fun h => rs ((flipE (fun i => !t i)) σ) (v h)) '' H) +
        (1 / 2) * sSup ((fun h => rs σ (v h)) '' H)) := Finset.sum_le_sum (fun σ _ => key σ)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Equiv.sum_comp (flipE (fun i => !t i)) (fun σ => sSup ((fun h => rs σ (v h)) '' H))]
        ring

lemma radI_shift {α : Type*} {m : ℕ} {H : Set α} (hne : H.Nonempty) (v : α → Fin m → ℝ)
    (d : Fin m → ℝ) (hv : Bdd H v) :
    radI H (fun h i => v h i + d i) ≤ radI H v := by
  unfold radI
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ ∑ σ : Fin m → Bool, (sSup ((fun h => rs σ (v h)) '' H) + rs σ d) := by
        apply Finset.sum_le_sum
        intro σ _
        apply sSup_le_of hne
        intro h hh
        rw [rs_add]
        have := le_sSup_of (bdd_rs hv σ) hh
        linarith
    _ = _ := by rw [Finset.sum_add_distrib, sum_rs, add_zero]

lemma img_eq {α X : Type*} (H : Set α) (F : α → X → ℝ) :
    {g : X → ℝ | ∃ h ∈ H, g = F h} = F '' H := by
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩

lemma erc_eq {α X : Type*} {m : ℕ} (H : Set α) (F : α → X → ℝ) (S : Fin m → X) :
    EmpiricalRademacherComplexity {g : X → ℝ | ∃ h ∈ H, g = F h} S =
      radI H (fun h i => F h (S i)) := by
  rw [img_eq]
  unfold EmpiricalRademacherComplexity radI rs sg
  simp only [Set.image_image]

lemma clamp_lip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_le]
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)

lemma mlf_clamp (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    MarginLossFunction ρ t = max 0 (min 1 (1 - t / ρ)) := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · have : t / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · have a1 : t / ρ ≤ 1 := (div_le_one hρ).mpr h2
    have a2 : 0 ≤ t / ρ := div_nonneg (by linarith) hρ.le
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have : 1 < t / ρ := (one_lt_div hρ).mpr (by linarith)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (x y : ℝ) :
    |MarginLossFunction ρ x - MarginLossFunction ρ y| ≤ (1 / ρ) * |x - y| := by
  rw [mlf_clamp ρ hρ, mlf_clamp ρ hρ]
  refine le_trans (clamp_lip _ _) (le_of_eq ?_)
  rw [show (1 - x / ρ) - (1 - y / ρ) = (y - x) / ρ by ring, abs_div, abs_of_pos hρ,
    abs_sub_comm]
  ring

lemma mlf_min (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    MarginLossFunction ρ (min t (2 * ρ)) = MarginLossFunction ρ t := by
  rcases le_total t (2 * ρ) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold MarginLossFunction
    split_ifs <;> linarith

lemma abs_iSup_le {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (B : ℝ)
    (hu : ∀ j, |u j| ≤ B) : |⨆ j, u j| ≤ B := by
  rw [abs_le]
  obtain ⟨j0⟩ := (inferInstance : Nonempty ι)
  constructor
  · have := (abs_le.1 (hu j0)).1
    exact le_trans this (le_ciSup (Set.finite_range u).bddAbove j0)
  · exact ciSup_le (fun j => (abs_le.1 (hu j)).2)


noncomputable def cc {X : Type*} {k : ℕ} (f : X → Fin k) (ρ : ℝ) (y : Fin k) (x : X) : ℝ :=
  if y = f x then 2 * ρ else 0

noncomputable def bθ {X : Type*} {k : ℕ} (f : X → Fin k) (ρ : ℝ) (h : X × Fin k → ℝ) (x : X) : ℝ :=
  ⨆ y, (h (x, y) - cc f ρ y x)

noncomputable def θm {X : Type*} {k : ℕ} (f : X → Fin k) (ρ : ℝ) (h : X × Fin k → ℝ) (x : X) : ℝ :=
  h (x, f x) - bθ f ρ h x

lemma abs_h_sub_cc {X : Type*} {k : ℕ} (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ)
    (h : X × Fin k → ℝ) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (y : Fin k) (x : X) :
    |h (x, y) - cc f ρ y x| ≤ M + 2 * ρ := by
  have h1 := abs_le.1 (hM (x, y))
  have : 0 ≤ cc f ρ y x ∧ cc f ρ y x ≤ 2 * ρ := by
    unfold cc; split_ifs <;> constructor <;> linarith
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma bθ_abs {X : Type*} {k : ℕ} [Nonempty (Fin k)] (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ)
    (h : X × Fin k → ℝ) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (x : X) :
    |bθ f ρ h x| ≤ M + 2 * ρ :=
  abs_iSup_le _ _ (fun y => abs_h_sub_cc f ρ hρ h M hM y x)

lemma θm_abs {X : Type*} {k : ℕ} [Nonempty (Fin k)] (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ)
    (h : X × Fin k → ℝ) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (x : X) :
    |θm f ρ h x| ≤ 2 * M + 2 * ρ := by
  have h1 := abs_le.1 (bθ_abs f ρ hρ h M hM x)
  have h2 := abs_le.1 (hM (x, f x))
  unfold θm; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma F1 {X : Type*} {k : ℕ} (hk : 2 ≤ k) (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ)
    (h : X × Fin k → ℝ) (x : X) :
    MarginLossFunction ρ (θm f ρ h x) = MarginLossFunction ρ (MarginFunction h x (f x)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y1, hy1⟩ : ∃ y1 : Fin k, y1 ≠ f x := by
    by_cases h0 : (f x).val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
  have hfin : BddAbove ((fun y' => h (x, y')) '' {y' | y' ≠ f x}) := (Set.toFinite _).bddAbove
  have hbdd : BddAbove (Set.range (fun y => h (x, y) - cc f ρ y x)) :=
    (Set.finite_range _).bddAbove
  have hU1 : bθ f ρ h x ≤ max (sSup ((fun y' => h (x, y')) '' {y' | y' ≠ f x}))
      (h (x, f x) - 2 * ρ) := by
    apply ciSup_le; intro y
    by_cases hy : y = f x
    · have : cc f ρ y x = 2 * ρ := by simp [cc, hy]
      rw [this, hy]; exact le_max_right _ _
    · have : cc f ρ y x = 0 := by simp [cc, hy]
      rw [this, sub_zero]
      exact le_trans (le_csSup hfin ⟨y, hy, rfl⟩) (le_max_left _ _)
  have hU2 : sSup ((fun y' => h (x, y')) '' {y' | y' ≠ f x}) ≤ bθ f ρ h x := by
    refine csSup_le (⟨h (x, y1), y1, hy1, rfl⟩ : ((fun y' => h (x, y')) '' {y' | y' ≠ f x}).Nonempty) ?_
    rintro _ ⟨y', hy', rfl⟩
    have : cc f ρ y' x = 0 := by simp only [cc]; rw [if_neg hy']
    calc h (x, y') = h (x, y') - cc f ρ y' x := by rw [this, sub_zero]
      _ ≤ _ := le_ciSup hbdd y'
  have hU3 : h (x, f x) - 2 * ρ ≤ bθ f ρ h x := by
    have : cc f ρ (f x) x = 2 * ρ := by simp [cc]
    calc _ = h (x, f x) - cc f ρ (f x) x := by rw [this]
      _ ≤ _ := le_ciSup hbdd (f x)
  have hb := le_antisymm hU1 (max_le hU2 hU3)
  have heq : θm f ρ h x = min (MarginFunction h x (f x)) (2 * ρ) := by
    unfold θm MarginFunction
    rw [hb]
    rcases le_total (sSup ((fun y' => h (x, y')) '' {y' | y' ≠ f x})) (h (x, f x) - 2 * ρ)
      with h1 | h1
    · rw [max_eq_right h1, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h1, min_eq_left (by linarith)]
  rw [heq, mlf_min ρ hρ]

end TLab

open TLab in
theorem solution {X : Type*} (k : ℕ) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M) (f : X → Fin k) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity {g : X → ℝ | ∃ h ∈ H, g = fun x => h (x, f x)} S ≤
      (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := by
  rcases H.eq_empty_or_nonempty with hH | hne
  · subst hH
    have e1 : {g : X → ℝ | ∃ h ∈ (∅ : Set (X × Fin k → ℝ)), g = fun x => h (x, f x)} = ∅ := by
      ext g; simp
    have e2 : Proj1 (∅ : Set (X × Fin k → ℝ)) = ∅ := by
      ext g; simp [Proj1]
    rw [e1, e2]
    simp [EmpiricalRademacherComplexity]
  obtain ⟨M, hM⟩ := hHb
  rw [erc_eq H (fun h x => h (x, f x)) S]
  have hcmp : ∀ y, radI H (fun h i => h (S i, y)) ≤
      EmpiricalRademacherComplexity (Proj1 H) S := by
    intro y
    unfold radI EmpiricalRademacherComplexity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro σ _
    apply sSup_le_of hne; intro h hh
    have hbP : BddAbove ((fun g : X → ℝ => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' Proj1 H) := by
      have := bdd_rs (H := Proj1 H) (v := fun g i => g (S i))
        ⟨M, by rintro g ⟨h', hh', y', rfl⟩ i; exact hM h' hh' _⟩ σ
      exact this
    exact le_csSup hbP ⟨fun x => h (x, y), ⟨h, hh, y, rfl⟩, rfl⟩
  have e : radI H (fun h i => h (S i, f (S i))) = radI H (fun h i => ∑ y : Fin k,
      (fun y h i => (if decide (f (S i) = y) then (1 : ℝ) else 0) * h (S i, y)) y h i) := by
    apply radI_congr; intro h _; funext i; simp
  rw [e]
  refine le_trans (radI_sum hne _ ?_) ?_
  · intro y
    refine ⟨M, fun h hh i => ?_⟩
    have h0 : 0 ≤ M := le_trans (abs_nonneg _) (hM h hh (S i, y))
    dsimp only
    split_ifs
    · simpa using hM h hh (S i, y)
    · simpa using h0
  · calc _ ≤ ∑ y : Fin k, EmpiricalRademacherComplexity (Proj1 H) S :=
          Finset.sum_le_sum (fun y _ => le_trans
            (radI_mask hne (fun i => decide (f (S i) = y)) (fun h i => h (S i, y))
              ⟨M, fun h hh i => hM h hh _⟩) (hcmp y))
      _ = _ := by simp
