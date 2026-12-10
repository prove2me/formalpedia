-- Prove2me | solution 1 for OnlineWass.exists_fluid_plan
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:12:02.668596+00:00
-- url     : https://prove2.me/submissions/2336be73-3f00-4912-ac09-06ce5d9dc012

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan

open Set Filter MeasureTheory
open scoped Topology

namespace OnlineWassPortFluid

open OnlineWass

/-! ### 1. Dyadic coordinate-bisection measurable argmax -/

private abbrev CoordBox (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

private def coordBoxSet {d : ℕ} (b : CoordBox d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Icc (b.1 j) (b.2 j)

private noncomputable def coordBoxMid {d : ℕ} (b : CoordBox d) : Fin d → ℝ :=
  fun j => (b.1 j + b.2 j) / 2

private noncomputable def splitLeft {d : ℕ} (j : Fin d) (b : CoordBox d) : CoordBox d :=
  (b.1, Function.update b.2 j ((b.1 j + b.2 j) / 2))

private noncomputable def splitRight {d : ℕ} (j : Fin d) (b : CoordBox d) : CoordBox d :=
  (Function.update b.1 j ((b.1 j + b.2 j) / 2), b.2)

private lemma coordBoxSet_isClosed {d : ℕ} (b : CoordBox d) : IsClosed (coordBoxSet b) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

private lemma coordBoxSet_splitLeft_subset {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet (splitLeft j b) ⊆ coordBoxSet b := by
  intro x hx i _
  have hxi := hx i (mem_univ i)
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self, mem_Icc] at hxi; exact ⟨hxi.1, by linarith⟩
  · simpa [splitLeft, Function.update_of_ne hij] using hxi

private lemma coordBoxSet_splitRight_subset {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet (splitRight j b) ⊆ coordBoxSet b := by
  intro x hx i _
  have hxi := hx i (mem_univ i)
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self, mem_Icc] at hxi; exact ⟨by linarith, hxi.2⟩
  · simpa [splitRight, Function.update_of_ne hij] using hxi

private lemma coordBoxSet_subset_union_split {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet b ⊆ coordBoxSet (splitLeft j b) ∪ coordBoxSet (splitRight j b) := by
  intro x hx
  by_cases hmid : x j ≤ (b.1 j + b.2 j) / 2
  · left; intro i _
    by_cases hij : i = j
    · subst hij; simpa [splitLeft, Function.update_self] using And.intro (hx i (mem_univ i)).1 hmid
    · simpa [splitLeft, Function.update_of_ne hij] using hx i (mem_univ i)
  · right; push Not at hmid; intro i _
    by_cases hij : i = j
    · subst hij; simpa [splitRight, Function.update_self] using And.intro hmid.le (hx i (mem_univ i)).2
    · simpa [splitRight, Function.update_of_ne hij] using hx i (mem_univ i)

private lemma coordBoxMid_mem {d : ℕ} {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i) :
    coordBoxMid b ∈ coordBoxSet b := fun i _ =>
  ⟨by dsimp [coordBoxMid]; linarith [hb i], by dsimp [coordBoxMid]; linarith [hb i]⟩

private lemma dist_le_of_mem_coordBoxSet {d : ℕ} {b : CoordBox d} {x y : Fin d → ℝ}
    (hx : x ∈ coordBoxSet b) (hy : y ∈ coordBoxSet b) {w : ℝ} (hw : 0 ≤ w)
    (hwidth : ∀ i, b.2 i - b.1 i ≤ w) : dist x y ≤ w := by
  rw [dist_pi_le_iff hw]; intro i; rw [Real.dist_eq, abs_le]
  have hxi : b.1 i ≤ x i ∧ x i ≤ b.2 i := hx i (mem_univ i)
  have hyi : b.1 i ≤ y i ∧ y i ≤ b.2 i := hy i (mem_univ i)
  constructor <;> linarith [hwidth i]

private lemma splitLeft_le {d : ℕ} (j : Fin d) {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i)
    (i : Fin d) : (splitLeft j b).1 i ≤ (splitLeft j b).2 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self]; linarith [hb i]
  · simpa [splitLeft, Function.update_of_ne hij] using hb i

private lemma splitRight_le {d : ℕ} (j : Fin d) {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i)
    (i : Fin d) : (splitRight j b).1 i ≤ (splitRight j b).2 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self]; linarith [hb i]
  · simpa [splitRight, Function.update_of_ne hij] using hb i

private lemma splitLeft_width {d : ℕ} (j : Fin d) (b : CoordBox d) (i : Fin d) :
    (splitLeft j b).2 i - (splitLeft j b).1 i =
      if i = j then (b.2 i - b.1 i) * (1 / 2 : ℝ) else b.2 i - b.1 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self, ↓reduceIte]; ring
  · simp [splitLeft, hij]

private lemma splitRight_width {d : ℕ} (j : Fin d) (b : CoordBox d) (i : Fin d) :
    (splitRight j b).2 i - (splitRight j b).1 i =
      if i = j then (b.2 i - b.1 i) * (1 / 2 : ℝ) else b.2 i - b.1 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self, ↓reduceIte]; ring
  · simp [splitRight, hij]

private lemma div_mod_step {d : ℕ} (hd : 0 < d) (n : ℕ) (i : Fin d) :
    (n + 1) / d + (if i.1 < (n + 1) % d then 1 else 0) =
      n / d + (if i.1 < n % d then 1 else 0) + (if i = ⟨n % d, Nat.mod_lt n hd⟩ then 1 else 0) := by
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hmlt : n % d < d := Nat.mod_lt n hd
  by_cases hwrap : n % d + 1 = d
  · have hsucc : n + 1 = d * (n / d + 1) := by linarith
    have hdiv : (n + 1) / d = n / d + 1 := by rw [hsucc, Nat.mul_div_right _ hd]
    have hmod : (n + 1) % d = 0 := by rw [hsucc, Nat.mul_mod_right]
    have hi_le : i.1 ≤ n % d := by omega
    by_cases hij : i = ⟨n % d, hmlt⟩
    · subst hij; simp [hdiv, hmod]
    · have hi_lt : i.1 < n % d := lt_of_le_of_ne hi_le (fun h => hij (Fin.ext h))
      simp [hdiv, hmod, hij, hi_lt]
  · have hlt : n % d + 1 < d := by omega
    have hdiv : (n + 1) / d = n / d := by
      have h1 : n + 1 = n % d + 1 + d * (n / d) := by linarith
      rw [h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (n + 1) % d = n % d + 1 := by
      have h1 : n + 1 = n % d + 1 + d * (n / d) := by linarith
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    by_cases hij : i = ⟨n % d, hmlt⟩
    · subst hij; simp [hdiv, hmod]
    · have hi_ne : i.1 ≠ n % d := fun h => hij (Fin.ext h)
      have hiff : (i.1 < n % d + 1) ↔ (i.1 < n % d) := by omega
      simp [hdiv, hmod, hij, hiff]

private lemma exists_measurable_argmax_compact_box {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    {F : Y → Set (Fin d → ℝ)} {u : (Fin d → ℝ) → Y → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF_ne : ∀ y, (F y).Nonempty)
    (hF_comp : ∀ y, IsCompact (F y))
    (hF_box : ∀ y, ∀ x ∈ F y, ∀ j, x j ∈ Icc (-R) R)
    (hu_cont : ∀ y, ContinuousOn (fun x => u x y) (F y))
    (hmeas_ne : ∀ (a b : Fin d → ℝ),
      MeasurableSet {y | (F y ∩ Set.univ.pi fun j => Icc (a j) (b j)).Nonempty})
    (hmeas_val : ∀ (a b : Fin d → ℝ),
      Measurable fun y => sSup ((fun x => u x y) '' (F y ∩ Set.univ.pi fun j => Icc (a j) (b j)))) :
    ∃ s : Y → (Fin d → ℝ), Measurable s ∧
      ∀ y, s y ∈ F y ∧ ∀ x ∈ F y, u x y ≤ u (s y) y := by
  classical
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ => 0, measurable_const, fun y => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hF_ne y
    have h0 : (0 : Fin 0 → ℝ) = x₀ := Subsingleton.elim _ _
    exact ⟨h0 ▸ hx₀, fun x _ => by rw [Subsingleton.elim x 0]⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let b₀ : CoordBox d := (fun _ => -R, fun _ => R)
    have hF_sub : ∀ y, F y ⊆ coordBoxSet b₀ := fun y x hx j _ => hF_box y x hx j
    have hval_full_meas : Measurable fun y => sSup ((fun x => u x y) '' F y) := by
      have heq : (fun y => sSup ((fun x => u x y) '' F y)) =
          fun y => sSup ((fun x => u x y) '' (F y ∩ Set.univ.pi fun j => Icc (b₀.1 j) (b₀.2 j))) := by
        ext y
        have hinter : F y ∩ Set.univ.pi (fun j => Icc (b₀.1 j) (b₀.2 j)) = F y :=
          Set.inter_eq_left.mpr (hF_sub y)
        rw [hinter]
      rw [heq]; exact hmeas_val b₀.1 b₀.2
    let goLeft : (n : ℕ) → CoordBox d → Y → Prop := fun n b y =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      let bl := splitLeft j b
      (F y ∩ coordBoxSet bl).Nonempty ∧
        sSup ((fun x => u x y) '' (F y ∩ coordBoxSet bl)) = sSup ((fun x => u x y) '' F y)
    have hgoLeft_meas : ∀ n b, MeasurableSet {y | goLeft n b y} := fun n b => by
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      let bl := splitLeft j b
      exact (hmeas_ne bl.1 bl.2).inter (measurableSet_eq_fun (hmeas_val bl.1 bl.2) hval_full_meas)
    let seqBox : Y → ℕ → CoordBox d := fun y => Nat.rec b₀ fun n b =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      if goLeft n b y then splitLeft j b else splitRight j b
    let boxPool : ℕ → Finset (CoordBox d) := Nat.rec {b₀} fun n S =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      S.biUnion fun b => {splitLeft j b, splitRight j b}
    have hpool : ∀ n y, seqBox y n ∈ boxPool n := by
      intro n; induction n with
      | zero => intro y; simp [seqBox, boxPool]
      | succ n ih =>
        intro y
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]
        change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
          else splitRight j (seqBox y n)) ∈
          (boxPool n).biUnion fun b => {splitLeft j b, splitRight j b}
        rw [Finset.mem_biUnion]; refine ⟨seqBox y n, ih y, ?_⟩; split_ifs <;> simp
    have hbox_meas : ∀ n b, MeasurableSet {y | seqBox y n = b} := by
      intro n; induction n with
      | zero =>
        intro b
        by_cases h : b₀ = b
        · have : {y : Y | seqBox y 0 = b} = Set.univ := by ext y; simp [seqBox, h]
          rw [this]; exact MeasurableSet.univ
        · have : {y : Y | seqBox y 0 = b} = ∅ := by ext y; simp [seqBox, h]
          rw [this]; exact MeasurableSet.empty
      | succ n ih =>
        intro b'
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have heq : {y | seqBox y (n + 1) = b'} =
            ⋃ b ∈ boxPool n, {y | seqBox y n = b} ∩
              ((if splitLeft j b = b' then {y | goLeft n b y} else ∅) ∪
               (if splitRight j b = b' then {y | ¬ goLeft n b y} else ∅)) := by
          ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, exists_prop]
          constructor
          · intro hy; refine ⟨seqBox y n, hpool n y, rfl, ?_⟩
            change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
              else splitRight j (seqBox y n)) = b' at hy
            by_cases hg : goLeft n (seqBox y n) y
            · left; simp only [hg, ↓reduceIte] at hy; simp [hy, hg]
            · right; simp only [hg, ↓reduceIte] at hy; simp [hy, hg]
          · rintro ⟨b, _, rfl, hlr⟩
            change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
              else splitRight j (seqBox y n)) = b'
            rcases hlr with hl | hr
            · split_ifs at hl with hEq
              · have hg : goLeft n (seqBox y n) y := hl; simp [hg, hEq]
              · exact False.elim hl
            · split_ifs at hr with hEq
              · have hg : ¬ goLeft n (seqBox y n) y := hr; simp [hg, hEq]
              · exact False.elim hr
        rw [heq]
        refine Finset.measurableSet_biUnion _ fun b _ => (ih b).inter ?_
        refine MeasurableSet.union ?_ ?_
        · split_ifs
          · exact hgoLeft_meas n b
          · exact MeasurableSet.empty
        · split_ifs
          · exact (hgoLeft_meas n b).compl
          · exact MeasurableSet.empty
    let xn : ℕ → Y → Fin d → ℝ := fun n y => coordBoxMid (seqBox y n)
    have hxn_meas : ∀ n, Measurable (xn n) := fun n U _ => by
      have hpre : xn n ⁻¹' U =
          ⋃ b ∈ (boxPool n).filter (fun b => coordBoxMid b ∈ U), {y | seqBox y n = b} := by
        ext y; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_ofPred_eq, exists_prop, xn]
        exact ⟨fun hy => ⟨seqBox y n, ⟨hpool n y, hy⟩, rfl⟩, fun ⟨b, ⟨_, hbU⟩, heq⟩ => heq ▸ hbU⟩
      rw [hpre]; exact Finset.measurableSet_biUnion _ fun b _ => hbox_meas n b
    have hbox_inv : ∀ y n,
        (∀ i, (seqBox y n).1 i ≤ (seqBox y n).2 i) ∧
        (∀ i : Fin d, (seqBox y n).2 i - (seqBox y n).1 i =
          (2 * R) * (1 / 2 : ℝ) ^ (n / d + if i.1 < n % d then 1 else 0)) := by
      intro y n; induction n with
      | zero => refine ⟨fun _ => by dsimp [seqBox, b₀]; linarith, fun i => by simp [seqBox, b₀]; ring⟩
      | succ n ih =>
        obtain ⟨hle, hwid⟩ := ih
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]; split_ifs
        · refine ⟨splitLeft_le j hle, fun i => ?_⟩
          rw [splitLeft_width, div_mod_step hd_pos n i, hwid i]
          by_cases hij : i = j <;> simp [hij, j, pow_succ, mul_assoc]
        · refine ⟨splitRight_le j hle, fun i => ?_⟩
          rw [splitRight_width, div_mod_step hd_pos n i, hwid i]
          by_cases hij : i = j <;> simp [hij, j, pow_succ, mul_assoc]
    have hwidth_le : ∀ y n i, (seqBox y n).2 i - (seqBox y n).1 i ≤
        (2 * R) * (1 / 2 : ℝ) ^ (n / d) := fun y n i => by
      rw [(hbox_inv y n).2 i]; split_ifs
      · rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n / d)]
      · simp
    have hbox_anti : ∀ y {m n}, m ≤ n → coordBoxSet (seqBox y n) ⊆ coordBoxSet (seqBox y m) := by
      intro y m n hmn; induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih =>
        refine Subset.trans ?_ ih
        change coordBoxSet (if goLeft k (seqBox y k) y then splitLeft _ (seqBox y k)
          else splitRight _ (seqBox y k)) ⊆ coordBoxSet (seqBox y k)
        split_ifs
        · exact coordBoxSet_splitLeft_subset _
        · exact coordBoxSet_splitRight_subset _
    have hmax_in : ∀ y n, ∃ z ∈ F y ∩ coordBoxSet (seqBox y n),
        ∀ x ∈ F y, u x y ≤ u z y := by
      intro y n
      have hfull_max : ∃ z ∈ F y, ∀ x ∈ F y, u x y ≤ u z y :=
        (hF_comp y).exists_isMaxOn (hF_ne y) (hu_cont y)
      have hsup_eq : ∀ z ∈ F y, (∀ x ∈ F y, u x y ≤ u z y) →
          u z y = sSup ((fun x => u x y) '' F y) := fun z hz hmax =>
        (show IsGreatest ((fun x => u x y) '' F y) (u z y) from
          ⟨⟨z, hz, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩).csSup_eq.symm
      induction n with
      | zero => obtain ⟨z, hz, hmax⟩ := hfull_max; exact ⟨z, ⟨hz, hF_sub y hz⟩, hmax⟩
      | succ n ih =>
        obtain ⟨z, ⟨hzF, hzB⟩, hzmax⟩ := ih
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]
        by_cases hg : goLeft n (seqBox y n) y
        · simp only [hg, ↓reduceIte]
          have hcompL : IsCompact (F y ∩ coordBoxSet (splitLeft j (seqBox y n))) :=
            (hF_comp y).inter_right (coordBoxSet_isClosed _)
          obtain ⟨z', hz'mem, hz'max⟩ :=
            hcompL.exists_isMaxOn hg.1 ((hu_cont y).mono Set.inter_subset_left)
          have hz'val : u z' y = sSup ((fun x => u x y) '' F y) := by
            rw [← hg.2]
            exact (show IsGreatest ((fun x => u x y) ''
                (F y ∩ coordBoxSet (splitLeft j (seqBox y n)))) (u z' y) from
              ⟨⟨z', hz'mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hz'max hx⟩).csSup_eq.symm
          exact ⟨z', hz'mem, fun x hx => by rw [hz'val, ← hsup_eq z hzF hzmax]; exact hzmax x hx⟩
        · simp only [hg, ↓reduceIte]
          rcases coordBoxSet_subset_union_split j hzB with hzL | hzR
          · exfalso; apply hg; refine ⟨⟨z, hzF, hzL⟩, ?_⟩
            have hgr : IsGreatest ((fun x => u x y) ''
                (F y ∩ coordBoxSet (splitLeft j (seqBox y n)))) (u z y) :=
              ⟨⟨z, ⟨hzF, hzL⟩, rfl⟩, by rintro _ ⟨x, ⟨hxF, _⟩, rfl⟩; exact hzmax x hxF⟩
            rw [hgr.csSup_eq, hsup_eq z hzF hzmax]
          · exact ⟨z, ⟨hzF, hzR⟩, hzmax⟩
    have hpow_zero : Tendsto (fun n : ℕ => (2 * R) * (1 / 2 : ℝ) ^ (n / d)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => n / d) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b * d, fun n hn => (Nat.le_div_iff_mul_le hd_pos).mpr hn⟩
      have hp : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hp.comp hdiv).const_mul (2 * R)
    have hcauchy : ∀ y, CauchySeq (fun n => xn n y) := fun y => by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hxm : xn m y ∈ coordBoxSet (seqBox y N) := hbox_anti y hm (coordBoxMid_mem (hbox_inv y m).1)
      have hxn' : xn n y ∈ coordBoxSet (seqBox y N) := hbox_anti y hn (coordBoxMid_mem (hbox_inv y n).1)
      have hdist : dist (xn m y) (xn n y) ≤ (2 * R) * (1 / 2 : ℝ) ^ (N / d) :=
        dist_le_of_mem_coordBoxSet hxm hxn' (by positivity) (hwidth_le y N)
      have hlt : (2 * R) * (1 / 2 : ℝ) ^ (N / d) < ε := by
        have := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
      exact hdist.trans_lt hlt
    let s : Y → Fin d → ℝ := fun y => limUnder atTop (fun n => xn n y)
    have htend : ∀ y, Tendsto (fun n => xn n y) atTop (𝓝 (s y)) := fun y =>
      (cauchySeq_tendsto_of_complete (hcauchy y)).choose_spec |> fun hlim => tendsto_nhds_limUnder ⟨_, hlim⟩
    have hs_meas : Measurable s :=
      (stronglyMeasurable_of_tendsto atTop (fun n => (hxn_meas n).stronglyMeasurable)
        (tendsto_pi_nhds.mpr htend)).measurable
    refine ⟨s, hs_meas, fun y => ?_⟩
    choose zn hzn_mem hzn_max using hmax_in y
    have hzn_tend : Tendsto zn atTop (𝓝 (s y)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (htend y)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : dist (zn n) (xn n y) ≤ (2 * R) * (1 / 2 : ℝ) ^ (n / d) :=
        dist_le_of_mem_coordBoxSet (hzn_mem n).2 (coordBoxMid_mem (hbox_inv y n).1)
          (by positivity) (hwidth_le y n)
      have h2 : (2 * R) * (1 / 2 : ℝ) ^ (n / d) < ε / 2 := by
        have := hN₂ n (le_of_max_le_right hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
      have h3 : dist (xn n y) (s y) < ε / 2 := hN₁ n (le_of_max_le_left hn)
      calc dist (zn n) (s y) ≤ dist (zn n) (xn n y) + dist (xn n y) (s y) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) h3
        _ = ε := add_halves ε
    have hs_mem : s y ∈ F y := (hF_comp y).isClosed.isSeqClosed (fun n => (hzn_mem n).1) hzn_tend
    refine ⟨hs_mem, fun x hx => ?_⟩
    have hu_lim : Tendsto (fun n => u (zn n) y) atTop (𝓝 (u (s y) y)) :=
      (hu_cont y (s y) hs_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn_tend
          (Eventually.of_forall fun n => (hzn_mem n).1))
    exact ge_of_tendsto hu_lim (Eventually.of_forall fun n => hzn_max n x hx)

/-! ### 2. Continuity, `h`, and Existence of a Dual Minimizer -/

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma continuous_f_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    Continuous (fun z : M.X × Θ => M.f z.1.1 z.2) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_f θ) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.f y θ - M.f x θ| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.f y θ' - M.f y θ| < ε / 2 :=
    lt_of_le_of_lt (dist_f_g_le M hA hρ hy θ' θ).1 (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.f y θ' - M.f x θ| = |(M.f y θ' - M.f y θ) + (M.f y θ - M.f x θ)| := by ring_nf
    _ ≤ |M.f y θ' - M.f y θ| + |M.f y θ - M.f x θ| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuousOn_lagrangian {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) :
    ContinuousOn (fun x => M.lagrangian p x θ) M.X := by
  unfold Model.lagrangian
  exact (hA.continuousOn_f θ).sub
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hA.continuousOn_g θ i))

private lemma continuous_lagrangian_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p : Fin m → ℝ) :
    Continuous (fun z : M.X × Θ => M.lagrangian p z.1.1 z.2) := by
  unfold Model.lagrangian
  exact (continuous_f_comp M hA hρ).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_g_comp M hA hρ i))

private lemma lagrangian_bddAbove {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) :
    BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := by
  refine ⟨1 + ∑ i : Fin m, |p i|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  unfold Model.lagrangian
  have hf : M.f x θ ≤ 1 := (abs_le.mp (hA.abs_f_le x hx θ)).2
  have hg : -(∑ i : Fin m, p i * M.g x θ i) ≤ ∑ i : Fin m, |p i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : -(p i * M.g x θ i) ≤ |p i * M.g x θ i| := neg_le_abs _
    rw [abs_mul, abs_of_nonneg (hA.g_nonneg x hx θ i)] at h1
    exact h1.trans (mul_le_of_le_one_right (abs_nonneg _) (hA.g_le_one x hx θ i))
  linarith

private lemma exists_lagrangian_max {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) :
    ∃ x ∈ M.X, M.lagrangian p x θ = h M p θ := by
  obtain ⟨x, hx, hmax⟩ := hA.isCompact_X.exists_isMaxOn ⟨0, hA.zero_mem⟩
    (continuousOn_lagrangian M hA p θ)
  refine ⟨x, hx, ?_⟩
  unfold OnlineWass.h
  exact (show IsGreatest ((fun y => M.lagrangian p y θ) '' M.X) (M.lagrangian p x θ) from
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩).csSup_eq.symm

private lemma h_abs_le {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) :
    |h M p θ| ≤ 1 + ∑ i : Fin m, |p i| := by
  obtain ⟨x, hx, heq⟩ := exists_lagrangian_max M hA p θ
  rw [← heq]; unfold Model.lagrangian
  calc |M.f x θ - ∑ i, p i * M.g x θ i|
      ≤ |M.f x θ| + |∑ i, p i * M.g x θ i| := abs_sub _ _
    _ ≤ 1 + ∑ i, |p i * M.g x θ i| := add_le_add (hA.abs_f_le x hx θ) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ i, |p i| := add_le_add le_rfl (Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hA.g_nonneg x hx θ i)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hA.g_le_one x hx θ i))

private lemma h_abs_sub_p {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p₁ p₂ : Fin m → ℝ) (θ : Θ) :
    |h M p₁ θ - h M p₂ θ| ≤ ∑ i : Fin m, |p₁ i - p₂ i| := by
  have h1 : ∀ q₁ q₂ : Fin m → ℝ, h M q₁ θ - h M q₂ θ ≤ ∑ i : Fin m, |q₁ i - q₂ i| := fun q₁ q₂ => by
    obtain ⟨x, hx, heq⟩ := exists_lagrangian_max M hA q₁ θ
    have hle : M.lagrangian q₂ x θ ≤ h M q₂ θ := le_csSup (lagrangian_bddAbove M hA q₂ θ) ⟨x, hx, rfl⟩
    rw [← heq]; unfold Model.lagrangian at hle ⊢
    have hdiff : M.f x θ - ∑ i, q₁ i * M.g x θ i - (M.f x θ - ∑ i, q₂ i * M.g x θ i) =
        ∑ i, (q₂ i - q₁ i) * M.g x θ i := by
      have h0 : M.f x θ - ∑ i, q₁ i * M.g x θ i - (M.f x θ - ∑ i, q₂ i * M.g x θ i) =
          ∑ i, q₂ i * M.g x θ i - ∑ i, q₁ i * M.g x θ i := by ring
      rw [h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
    have hsum : ∑ i, (q₂ i - q₁ i) * M.g x θ i ≤ ∑ i, |q₁ i - q₂ i| :=
      Finset.sum_le_sum fun i _ => by
        calc (q₂ i - q₁ i) * M.g x θ i ≤ |q₂ i - q₁ i| * M.g x θ i :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hA.g_nonneg x hx θ i)
          _ ≤ |q₂ i - q₁ i| := mul_le_of_le_one_right (abs_nonneg _) (hA.g_le_one x hx θ i)
          _ = |q₁ i - q₂ i| := abs_sub_comm _ _
    linarith
  have h2 := h1 p₂ p₁
  have habs : ∑ i : Fin m, |p₂ i - p₁ i| = ∑ i : Fin m, |p₁ i - p₂ i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  exact abs_le.mpr ⟨by linarith, h1 p₁ p₂⟩

private lemma h_abs_sub_theta {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p : Fin m → ℝ) (θ₁ θ₂ : Θ) :
    |h M p θ₁ - h M p θ₂| ≤ (1 + ∑ i : Fin m, |p i|) * dist θ₁ θ₂ := by
  have h1 : ∀ a b : Θ, h M p a - h M p b ≤ (1 + ∑ i : Fin m, |p i|) * dist a b := fun a b => by
    obtain ⟨x, hx, heq⟩ := exists_lagrangian_max M hA p a
    have hle : M.lagrangian p x b ≤ h M p b := le_csSup (lagrangian_bddAbove M hA p b) ⟨x, hx, rfl⟩
    rw [← heq]; unfold Model.lagrangian at hle ⊢
    have hfg := dist_f_g_le M hA hρ hx a b
    have hf : M.f x a - M.f x b ≤ dist a b := (abs_le.mp hfg.1).2
    have hg : ∑ i, p i * M.g x b i - ∑ i, p i * M.g x a i ≤ (∑ i, |p i|) * dist a b := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      calc p i * (M.g x b i - M.g x a i) ≤ |p i * (M.g x b i - M.g x a i)| := le_abs_self _
        _ = |p i| * |M.g x a i - M.g x b i| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |p i| * dist a b := mul_le_mul_of_nonneg_left (hfg.2 i) (abs_nonneg _)
    linarith
  have h2 := h1 θ₂ θ₁
  rw [dist_comm] at h2
  exact abs_le.mpr ⟨by linarith, h1 θ₁ θ₂⟩

private lemma continuous_h_theta {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p : Fin m → ℝ) :
    Continuous (fun θ => h M p θ) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  set L : ℝ := 1 + ∑ i : Fin m, |p i|
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun θ' hlt => ?_⟩
  rw [Real.dist_eq]
  calc |h M p θ' - h M p θ| ≤ L * dist θ' θ := h_abs_sub_theta M hA hρ p θ' θ
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma integrable_h {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p : Fin m → ℝ)
    (μ : Measure Θ) [IsFiniteMeasure μ] :
    Integrable (fun θ => h M p θ) μ :=
  Integrable.of_bound (continuous_h_theta M hA hρ p).measurable.aestronglyMeasurable
    (1 + ∑ i : Fin m, |p i|)
    (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact h_abs_le M hA p θ)

private lemma h_trunc_eq {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hf0 : ∀ θ, 0 ≤ M.f 0 θ)
    {p : Fin m → ℝ} (hp : 0 ≤ p) (θ : Θ) :
    h M (fun i => min (p i) q) θ = h M p θ := by
  let pt : Fin m → ℝ := fun i => min (p i) q
  have hpt_le : ∀ i, pt i ≤ p i := fun i => min_le_left _ _
  have hpt_nn : ∀ i, 0 ≤ pt i := fun i => le_min (hp i) hA.q_pos.le
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 0, hA.zero_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hbig : ∃ i : Fin m, q < p i ∧ 0 < M.g x θ i
    · obtain ⟨i₀, hi₀_gt, hi₀_g⟩ := hbig
      have hpt_i0 : pt i₀ = q := min_eq_right hi₀_gt.le
      have hsum_ge : q * M.g x θ i₀ ≤ ∑ i : Fin m, pt i * M.g x θ i := by
        rw [← hpt_i0]
        exact Finset.single_le_sum (f := fun i => pt i * M.g x θ i)
          (fun i _ => mul_nonneg (hpt_nn i) (hA.g_nonneg x hx θ i)) (Finset.mem_univ i₀)
      have hlag_le : M.lagrangian pt x θ ≤ 0 := by
        unfold Model.lagrangian
        linarith [hA.f_le_q_mul_g x hx θ i₀ hi₀_g]
      have h0_le : 0 ≤ h M p θ := by
        have h0 : M.lagrangian p 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
        exact (hf0 θ).trans (h0 ▸ le_csSup (lagrangian_bddAbove M hA.toAssumption1ab p θ) ⟨0, hA.zero_mem, rfl⟩)
      exact hlag_le.trans h0_le
    · push Not at hbig
      have hsum_eq : ∑ i : Fin m, pt i * M.g x θ i = ∑ i : Fin m, p i * M.g x θ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hle : p i ≤ q
        · simp [pt, min_eq_left hle]
        · push Not at hle
          have hg0 : M.g x θ i = 0 := le_antisymm (hbig i hle) (hA.g_nonneg x hx θ i)
          simp [hg0]
      have hlag_eq : M.lagrangian pt x θ = M.lagrangian p x θ := by
        unfold Model.lagrangian; rw [hsum_eq]
      change M.lagrangian pt x θ ≤ h M p θ
      rw [hlag_eq]
      exact le_csSup (lagrangian_bddAbove M hA.toAssumption1ab p θ) ⟨x, hx, rfl⟩
  · refine csSup_le ⟨_, 0, hA.zero_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hlag_le : M.lagrangian p x θ ≤ M.lagrangian pt x θ := by
      unfold Model.lagrangian
      have hsum : ∑ i, pt i * M.g x θ i ≤ ∑ i, p i * M.g x θ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpt_le i) (hA.g_nonneg x hx θ i)
      linarith
    exact hlag_le.trans (le_csSup (lagrangian_bddAbove M hA.toAssumption1ab pt θ) ⟨x, hx, rfl⟩)

private lemma continuous_dual {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (c : Fin m → ℝ)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    Continuous (dual M c Phat) := by
  unfold dual
  refine (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).add ?_
  refine continuous_finsetSum _ fun t _ => ?_
  rw [Metric.continuous_iff]; intro p ε hε
  by_cases hm : m = 0
  · refine ⟨1, zero_lt_one, fun p' _ => ?_⟩
    have hp' : p' = p := by ext i; exact Fin.elim0 (hm ▸ i)
    simp [hp', hε]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine ⟨ε / (m : ℝ), div_pos hε hm_pos, fun p' hlt => ?_⟩
    rw [Real.dist_eq]; unfold LQ
    rw [← integral_sub (integrable_h M hA hρ p' (Phat t)) (integrable_h M hA hρ p (Phat t))]
    have hnorm : ‖∫ θ, (h M p' θ - h M p θ) ∂Phat t‖ ≤ ∫ θ, ‖h M p' θ - h M p θ‖ ∂Phat t :=
      norm_integral_le_integral_norm _
    have hbound : ∫ θ, ‖h M p' θ - h M p θ‖ ∂Phat t ≤ ∑ i : Fin m, |p' i - p i| := by
      have hint_abs : Integrable (fun θ => ‖h M p' θ - h M p θ‖) (Phat t) :=
        ((integrable_h M hA hρ p' (Phat t)).sub (integrable_h M hA hρ p (Phat t))).norm
      have hle := integral_mono hint_abs (integrable_const (∑ i : Fin m, |p' i - p i|))
        fun θ => by rw [Real.norm_eq_abs]; exact h_abs_sub_p M hA p' p θ
      simpa [integral_const] using hle
    have hsum_lt : ∑ i : Fin m, |p' i - p i| < ε := by
      have hsum_le : ∑ i : Fin m, |p' i - p i| ≤ (m : ℝ) * dist p' p := by
        calc ∑ i : Fin m, |p' i - p i| ≤ ∑ _i : Fin m, dist p' p :=
              Finset.sum_le_sum fun i _ => by simpa [Real.dist_eq] using dist_le_pi_dist p' p i
          _ = (m : ℝ) * dist p' p := by simp
      calc ∑ i : Fin m, |p' i - p i| ≤ (m : ℝ) * dist p' p := hsum_le
        _ < (m : ℝ) * (ε / (m : ℝ)) := mul_lt_mul_of_pos_left hlt hm_pos
        _ = ε := mul_div_cancel₀ ε hm_pos.ne'
    have hle_abs : |∫ θ, (h M p' θ - h M p θ) ∂Phat t| ≤ ∑ i : Fin m, |p' i - p i| := by
      simpa [Real.norm_eq_abs] using hnorm.trans hbound
    exact hle_abs.trans_lt hsum_lt

private lemma exists_dual_minimizer {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    ∃ p, IsDualMinimizer M c Phat p := by
  let B : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc 0 q
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hB_ne : B.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, hA.q_pos.le⟩⟩
  obtain ⟨p, hpB, hpMin⟩ := hB_comp.exists_isMinOn hB_ne (continuous_dual M hA.toAssumption1ab hρ c Phat).continuousOn
  refine ⟨p, fun i => (hpB i (mem_univ i)).1, fun p' hp' => ?_⟩
  let pt : Fin m → ℝ := fun i => min (p' i) q
  have hptB : pt ∈ B := fun i _ => ⟨le_min (hp' i) hA.q_pos.le, min_le_right _ _⟩
  have hdual_le : dual M c Phat pt ≤ dual M c Phat p' := by
    unfold dual
    have hc_le : ∑ i, pt i * c i ≤ ∑ i, p' i * c i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hc i)
    have hLQ_eq : ∑ t, LQ M (Phat t) pt = ∑ t, LQ M (Phat t) p' :=
      Finset.sum_congr rfl fun t _ => by
        unfold LQ; exact integral_congr_ae (Eventually.of_forall fun θ => h_trunc_eq M q hA hf0 hp' θ)
    linarith
  exact (hpMin hptB).trans hdual_le

/-! ### 3. Argmax Set `A(θ)` and Measurable Linear Minimization on `A(θ)` -/

private def argmaxSet {k m : ℕ} {Θ : Type*} (M : Model k m Θ) (p : Fin m → ℝ) (θ : Θ) :
    Set (Fin k → ℝ) :=
  {x ∈ M.X | M.lagrangian p x θ = h M p θ}

private lemma mem_argmaxSet_iff {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) (x : Fin k → ℝ) :
    x ∈ argmaxSet M p θ ↔ x ∈ M.X ∧ IsMaxOn (fun y => M.lagrangian p y θ) M.X x := by
  constructor
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun y hy => ?_⟩
    show M.lagrangian p y θ ≤ M.lagrangian p x θ
    rw [heq]; exact le_csSup (lagrangian_bddAbove M hA p θ) ⟨y, hy, rfl⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    unfold OnlineWass.h
    exact (show IsGreatest ((fun y => M.lagrangian p y θ) '' M.X) (M.lagrangian p x θ) from
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩).csSup_eq.symm

private lemma isCompact_argmaxSet {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (θ : Θ) :
    IsCompact (argmaxSet M p θ) := by
  have hcl : IsClosed (M.X ∩ (fun x => M.lagrangian p x θ) ⁻¹' {h M p θ}) :=
    (continuousOn_lagrangian M hA p θ).preimage_isClosed_of_isClosed hA.isCompact_X.isClosed isClosed_singleton
  have hEq : argmaxSet M p θ = M.X ∩ (M.X ∩ (fun x => M.lagrangian p x θ) ⁻¹' {h M p θ}) := by
    ext x; simp [argmaxSet]
  rw [hEq]; exact hA.isCompact_X.inter_right hcl

private lemma convex_argmaxSet {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) {p : Fin m → ℝ} (hp : 0 ≤ p) (θ : Θ) :
    Convex ℝ (argmaxSet M p θ) := by
  intro x hx y hy a b ha hb hab
  have hmem : a • x + b • y ∈ M.X := hA.convex_X hx.1 hy.1 ha hb hab
  refine ⟨hmem, le_antisymm (le_csSup (lagrangian_bddAbove M hA.toAssumption1ab p θ) ⟨_, hmem, rfl⟩) ?_⟩
  have hf := hA.concaveOn_f θ |>.2 hx.1 hy.1 ha hb hab
  have hg : ∀ i, M.g (a • x + b • y) θ i ≤ a * M.g x θ i + b * M.g y θ i := fun i =>
    hA.convexOn_g θ i |>.2 hx.1 hy.1 ha hb hab
  have hsum_g : ∑ i, p i * M.g (a • x + b • y) θ i ≤
      a * ∑ i, p i * M.g x θ i + b * ∑ i, p i * M.g y θ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hg i) (hp i)
    linarith
  have hax : a * h M p θ = a * M.lagrangian p x θ := by rw [hx.2]
  have hby : b * h M p θ = b * M.lagrangian p y θ := by rw [hy.2]
  have habh : a * h M p θ + b * h M p θ = h M p θ := by
    calc a * h M p θ + b * h M p θ = (a + b) * h M p θ := by ring
      _ = h M p θ := by rw [hab, one_mul]
  unfold Model.lagrangian at hax hby ⊢
  simp only [smul_eq_mul] at hf
  linarith

private lemma g_sum_eq_of_mem_argmaxSet {k m : ℕ} {Θ : Type*} {ι : Type*}
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) {p : Fin m → ℝ} (hp : 0 ≤ p) (θ : Θ)
    {s : Finset ι} {w : ι → ℝ} {z : ι → Fin k → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j = 1) (hz : ∀ j ∈ s, z j ∈ argmaxSet M p θ) :
    (∑ j ∈ s, w j • z j) ∈ argmaxSet M p θ ∧
    (∀ i, M.g (∑ j ∈ s, w j • z j) θ i ≤ ∑ j ∈ s, w j * M.g (z j) θ i) ∧
    (∀ i, 0 < p i → M.g (∑ j ∈ s, w j • z j) θ i = ∑ j ∈ s, w j * M.g (z j) θ i) := by
  have hmemA : (∑ j ∈ s, w j • z j) ∈ argmaxSet M p θ :=
    (convex_argmaxSet M q hA hp θ).sum_mem hw_nn hw_sum hz
  have hg_le : ∀ i, M.g (∑ j ∈ s, w j • z j) θ i ≤ ∑ j ∈ s, w j * M.g (z j) θ i := fun i => by
    simpa [smul_eq_mul] using (hA.convexOn_g θ i).map_sum_le hw_nn hw_sum (fun j hj => (hz j hj).1)
  have hf_ge : ∑ j ∈ s, w j * M.f (z j) θ ≤ M.f (∑ j ∈ s, w j • z j) θ := by
    simpa [smul_eq_mul] using (hA.concaveOn_f θ).le_map_sum hw_nn hw_sum (fun j hj => (hz j hj).1)
  have hlag_eq : M.f (∑ j ∈ s, w j • z j) θ - ∑ i, p i * M.g (∑ j ∈ s, w j • z j) θ i =
      ∑ j ∈ s, w j * (M.f (z j) θ - ∑ i, p i * M.g (z j) θ i) := by
    have hlhs : M.lagrangian p (∑ j ∈ s, w j • z j) θ = h M p θ := hmemA.2
    have hrhs : ∑ j ∈ s, w j * M.lagrangian p (z j) θ = h M p θ := by
      calc ∑ j ∈ s, w j * M.lagrangian p (z j) θ = ∑ j ∈ s, w j * h M p θ :=
            Finset.sum_congr rfl fun j hj => by rw [(hz j hj).2]
        _ = (∑ j ∈ s, w j) * h M p θ := (Finset.sum_mul _ _ _).symm
        _ = h M p θ := by rw [hw_sum, one_mul]
    simpa [Model.lagrangian] using hlhs.trans hrhs.symm
  have hdiff_sum : ∑ i : Fin m, p i * ((∑ j ∈ s, w j * M.g (z j) θ i) - M.g (∑ j ∈ s, w j • z j) θ i) ≤ 0 := by
    have hexp : ∑ j ∈ s, w j * (M.f (z j) θ - ∑ i, p i * M.g (z j) θ i) =
        (∑ j ∈ s, w j * M.f (z j) θ) - ∑ i, p i * (∑ j ∈ s, w j * M.g (z j) θ i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp] at hlag_eq
    have hrew : ∑ i : Fin m, p i * ((∑ j ∈ s, w j * M.g (z j) θ i) - M.g (∑ j ∈ s, w j • z j) θ i) =
        (∑ i, p i * (∑ j ∈ s, w j * M.g (z j) θ i)) - ∑ i, p i * M.g (∑ j ∈ s, w j • z j) θ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  refine ⟨hmemA, hg_le, fun i hi => ?_⟩
  have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ p r * ((∑ j ∈ s, w j * M.g (z j) θ r) - M.g (∑ j ∈ s, w j • z j) θ r) := fun r _ =>
    mul_nonneg (hp r) (sub_nonneg.mpr (hg_le r))
  have hsum_zero : ∑ r : Fin m, p r * ((∑ j ∈ s, w j * M.g (z j) θ r) - M.g (∑ j ∈ s, w j • z j) θ r) = 0 :=
    le_antisymm hdiff_sum (Finset.sum_nonneg hterm_nn)
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i (Finset.mem_univ i)
  have hsub0 : (∑ j ∈ s, w j * M.g (z j) θ i) - M.g (∑ j ∈ s, w j • z j) θ i = 0 :=
    (mul_eq_zero.mp hi_zero).resolve_left hi.ne'
  linarith

private lemma isClosed_nonempty_argmaxSet_inter {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p : Fin m → ℝ)
    {C : Set (Fin k → ℝ)} (hC : IsClosed C) :
    IsClosed {θ : Θ | (argmaxSet M p θ ∩ C).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro θn θ hθn htend
  choose xn hxnA hxnC using hθn
  obtain ⟨x, hxX, φ, hφ_mono, hx_tend⟩ := hA.isCompact_X.tendsto_subseq (fun n => (hxnA n).1)
  have hθ_sub : Tendsto (fun n => θn (φ n)) atTop (𝓝 θ) := htend.comp hφ_mono.tendsto_atTop
  have hpair : Tendsto (fun n => ((⟨xn (φ n), (hxnA (φ n)).1⟩ : M.X), θn (φ n)))
      atTop (𝓝 ((⟨x, hxX⟩ : M.X), θ)) :=
    (tendsto_subtype_rng.mpr hx_tend).prodMk_nhds hθ_sub
  have hlag_lim : Tendsto (fun n => M.lagrangian p (xn (φ n)) (θn (φ n)))
      atTop (𝓝 (M.lagrangian p x θ)) :=
    (continuous_lagrangian_comp M hA hρ p).continuousAt.tendsto.comp hpair
  have hh_lim : Tendsto (fun n => h M p (θn (φ n))) atTop (𝓝 (h M p θ)) :=
    (continuous_h_theta M hA hρ p).continuousAt.tendsto.comp hθ_sub
  have hlag_lim' : Tendsto (fun n => h M p (θn (φ n))) atTop (𝓝 (M.lagrangian p x θ)) :=
    hlag_lim.congr fun n => (hxnA (φ n)).2
  have heq : M.lagrangian p x θ = h M p θ := tendsto_nhds_unique hlag_lim' hh_lim
  exact ⟨x, ⟨hxX, heq⟩, hC.isSeqClosed (fun n => hxnC (φ n)) hx_tend⟩

private lemma exists_measurable_argmax_linear {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (p d : Fin m → ℝ) :
    ∃ s : Θ → Fin k → ℝ, Measurable s ∧
      ∀ θ, s θ ∈ argmaxSet M p θ ∧
        ∀ x ∈ argmaxSet M p θ, ∑ i, d i * M.g (s θ) θ i ≤ ∑ i, d i * M.g x θ i := by
  obtain ⟨r, hr⟩ := hA.isCompact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max r 0
  have hR_pos : 0 ≤ R := le_max_right r 0
  have hX_box : ∀ x ∈ M.X, ∀ j : Fin k, x j ∈ Set.Icc (-R) R := fun x hx j => by
    have h := (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))) hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    have habs : |x j| ≤ R := by
      have h1 : ‖x j‖ ≤ R := (norm_le_pi_norm x j).trans h
      rwa [Real.norm_eq_abs] at h1
    exact abs_le.mp habs
  let u : (Fin k → ℝ) → Θ → ℝ := fun x θ => -∑ i, d i * M.g x θ i
  have hu_cont_comp : Continuous (fun z : M.X × Θ => u z.1.1 z.2) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_g_comp M hA hρ i)).neg
  have hF_ne : ∀ θ, (argmaxSet M p θ).Nonempty := fun θ => by
    obtain ⟨x, hx, heq⟩ := exists_lagrangian_max M hA p θ; exact ⟨x, hx, heq⟩
  have hF_comp : ∀ θ, IsCompact (argmaxSet M p θ) := fun θ => isCompact_argmaxSet M hA p θ
  have hF_box : ∀ θ, ∀ x ∈ argmaxSet M p θ, ∀ j, x j ∈ Icc (-R) R := fun _ x hx j => hX_box x hx.1 j
  have hu_cont : ∀ θ, ContinuousOn (fun x => u x θ) (argmaxSet M p θ) := fun θ =>
    ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hA.continuousOn_g θ i)).neg).mono
      (fun _ hx => hx.1)
  have hmeas_ne : ∀ (a b : Fin k → ℝ),
      MeasurableSet {θ | (argmaxSet M p θ ∩ Set.univ.pi fun j => Icc (a j) (b j)).Nonempty} := fun a b =>
    (isClosed_nonempty_argmaxSet_inter M hA hρ p (isClosed_set_pi fun _ _ => isClosed_Icc)).measurableSet
  have hmeas_val : ∀ (a b : Fin k → ℝ),
      Measurable fun θ => sSup ((fun x => u x θ) '' (argmaxSet M p θ ∩ Set.univ.pi fun j => Icc (a j) (b j))) := by
    intro a b
    set C : Set (Fin k → ℝ) := Set.univ.pi fun j => Icc (a j) (b j)
    have hC : IsClosed C := isClosed_set_pi fun _ _ => isClosed_Icc
    set S_ne : Set Θ := {θ | (argmaxSet M p θ ∩ C).Nonempty}
    have hSne_cl : IsClosed S_ne := isClosed_nonempty_argmaxSet_inter M hA hρ p hC
    have hsuper_cl : ∀ α : ℝ, IsClosed (S_ne ∩ {θ | α ≤ sSup ((fun x => u x θ) '' (argmaxSet M p θ ∩ C))}) := by
      intro α; rw [← isSeqClosed_iff_isClosed]
      intro θn θ hθn htend
      have hopt_n : ∀ n, ∃ x ∈ argmaxSet M p (θn n) ∩ C, α ≤ u x (θn n) := fun n => by
        have hcomp_n : IsCompact (argmaxSet M p (θn n) ∩ C) := (hF_comp (θn n)).inter_right hC
        obtain ⟨x₀, hx₀, hx₀max⟩ := hcomp_n.exists_isMaxOn (hθn n).1 ((hu_cont (θn n)).mono Set.inter_subset_left)
        refine ⟨x₀, hx₀, (hθn n).2.trans (csSup_le ((hθn n).1.image _) ?_)⟩
        rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx
      choose xn hxn_mem hxn_u using hopt_n
      obtain ⟨x, hxX, φ, hφ_mono, hx_tend⟩ := hA.isCompact_X.tendsto_subseq (fun n => (hxn_mem n).1.1)
      have hθ_sub : Tendsto (fun n => θn (φ n)) atTop (𝓝 θ) := htend.comp hφ_mono.tendsto_atTop
      have hpair : Tendsto (fun n => ((⟨xn (φ n), (hxn_mem (φ n)).1.1⟩ : M.X), θn (φ n)))
          atTop (𝓝 ((⟨x, hxX⟩ : M.X), θ)) :=
        (tendsto_subtype_rng.mpr hx_tend).prodMk_nhds hθ_sub
      have hxA : x ∈ argmaxSet M p θ := by
        refine ⟨hxX, ?_⟩
        have hlag_lim : Tendsto (fun n => M.lagrangian p (xn (φ n)) (θn (φ n)))
            atTop (𝓝 (M.lagrangian p x θ)) :=
          (continuous_lagrangian_comp M hA hρ p).continuousAt.tendsto.comp hpair
        have hh_lim : Tendsto (fun n => h M p (θn (φ n))) atTop (𝓝 (h M p θ)) :=
          (continuous_h_theta M hA hρ p).continuousAt.tendsto.comp hθ_sub
        exact tendsto_nhds_unique (hlag_lim.congr fun n => (hxn_mem (φ n)).1.2) hh_lim
      have hxC : x ∈ C := hC.isSeqClosed (fun n => (hxn_mem (φ n)).2) hx_tend
      have hxu : α ≤ u x θ :=
        ge_of_tendsto (hu_cont_comp.continuousAt.tendsto.comp hpair) (Eventually.of_forall fun n => hxn_u (φ n))
      have hbdd : BddAbove ((fun y => u y θ) '' (argmaxSet M p θ ∩ C)) := by
        refine ⟨∑ i : Fin m, |d i|, ?_⟩
        rintro _ ⟨y, hy, rfl⟩; dsimp only [u]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        calc -(d i * M.g y θ i) ≤ |d i * M.g y θ i| := neg_le_abs _
          _ = |d i| * M.g y θ i := by rw [abs_mul, abs_of_nonneg (hA.g_nonneg y hy.1.1 θ i)]
          _ ≤ |d i| := mul_le_of_le_one_right (abs_nonneg _) (hA.g_le_one y hy.1.1 θ i)
      exact ⟨⟨x, hxA, hxC⟩, hxu.trans (le_csSup hbdd ⟨x, ⟨hxA, hxC⟩, rfl⟩)⟩
    refine measurable_of_Ici fun α => ?_
    have hpre : (fun θ => sSup ((fun x => u x θ) '' (argmaxSet M p θ ∩ C))) ⁻¹' Set.Ici α =
        (S_ne ∩ {θ | α ≤ sSup ((fun x => u x θ) '' (argmaxSet M p θ ∩ C))}) ∪
        (if α ≤ 0 then S_neᶜ else ∅) := by
      ext θ
      by_cases hne : θ ∈ S_ne
      · simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, hne, true_and]
        split_ifs <;> simp [hne]
      · have hemp : argmaxSet M p θ ∩ C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp only [mem_preimage, mem_Ici, hemp, Set.image_empty, Real.sSup_empty, mem_union,
          mem_inter_iff, hne, false_and, false_or]
        split_ifs with ha0
        · simp [ha0, hne]
        · simp [ha0]
    rw [hpre]
    refine (hsuper_cl α).measurableSet.union ?_
    split_ifs
    · exact hSne_cl.measurableSet.compl
    · exact MeasurableSet.empty
  obtain ⟨s, hs_meas, hs_opt⟩ := exists_measurable_argmax_compact_box hR_pos
    hF_ne hF_comp hF_box hu_cont hmeas_ne hmeas_val
  exact ⟨s, hs_meas, fun θ => ⟨(hs_opt θ).1, fun x hx => neg_le_neg_iff.mp ((hs_opt θ).2 x hx)⟩⟩

/-! ### 4. Danskin Directional Derivative of `h` -/

private lemma tendsto_h_diff_quot {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p d : Fin m → ℝ) (θ : Θ)
    {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ argmaxSet M p θ)
    (hx₀_min : ∀ x ∈ argmaxSet M p θ, ∑ i, d i * M.g x₀ θ i ≤ ∑ i, d i * M.g x θ i)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_zero : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => (h M (p + t n • d) θ - h M p θ) / t n) atTop
      (𝓝 (-∑ i, d i * M.g x₀ θ i)) := by
  have hge : ∀ n, -∑ i, d i * M.g x₀ θ i ≤ (h M (p + t n • d) θ - h M p θ) / t n := fun n => by
    have hle : M.lagrangian (p + t n • d) x₀ θ ≤ h M (p + t n • d) θ :=
      le_csSup (lagrangian_bddAbove M hA (p + t n • d) θ) ⟨x₀, hx₀.1, rfl⟩
    have hrew : M.lagrangian (p + t n • d) x₀ θ = h M p θ - t n * ∑ i, d i * M.g x₀ θ i := by
      rw [← hx₀.2]; unfold Model.lagrangian
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [le_div_iff₀ (ht_pos n)]; linarith
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, -∑ i, d i * M.g x₀ θ i + ε ≤ (h M (p + t n • d) θ - h M p θ) / t n := fun N => by
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge n))] at hdist
    exact ⟨n, hn, by linarith⟩
  have hsub_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ r, -∑ i, d i * M.g x₀ θ i + ε ≤ (h M (p + t (φ r) • d) θ - h M p θ) / t (φ r) := by
    let next : ℕ → ℕ := fun N => (hex N).choose
    have hnext_ge : ∀ N, N ≤ next N := fun N => (hex N).choose_spec.1
    have hnext_p : ∀ N, -∑ i, d i * M.g x₀ θ i + ε ≤ (h M (p + t (next N) • d) θ - h M p θ) / t (next N) :=
      fun N => (hex N).choose_spec.2
    let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev => next (prev + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun r =>
      Nat.lt_of_succ_le (hnext_ge (φ r + 1))
    refine ⟨φ, hφ_mono, fun r => ?_⟩
    cases r with
    | zero => exact hnext_p 0
    | succ r => exact hnext_p (φ r + 1)
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := hsub_seq
  have hopt_r : ∀ r, ∃ x ∈ M.X, M.lagrangian (p + t (φ r) • d) x θ = h M (p + t (φ r) • d) θ :=
    fun r => exists_lagrangian_max M hA (p + t (φ r) • d) θ
  choose xr hxr_X hxr_eq using hopt_r
  obtain ⟨xstar, hxstar_X, ψ, hψ_mono, hxstar_tend⟩ := hA.isCompact_X.tendsto_subseq hxr_X
  have ht_sub : Tendsto (fun r => t (φ (ψ r))) atTop (𝓝 0) :=
    ht_zero.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hlag_lim : Tendsto (fun r => M.lagrangian p (xr (ψ r)) θ) atTop (𝓝 (M.lagrangian p xstar θ)) :=
    ((continuousOn_lagrangian M hA p θ) xstar hxstar_X).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxstar_tend
        (Eventually.of_forall fun r => hxr_X (ψ r)))
  have hdg_lim : Tendsto (fun r => ∑ i, d i * M.g (xr (ψ r)) θ i) atTop (𝓝 (∑ i, d i * M.g xstar θ i)) :=
    ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hA.continuousOn_g θ i)) xstar hxstar_X).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxstar_tend
        (Eventually.of_forall fun r => hxr_X (ψ r)))
  have hh_lim : Tendsto (fun r => h M (p + t (φ (ψ r)) • d) θ) atTop (𝓝 (h M p θ)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hmul_zero : Tendsto (fun r => t (φ (ψ r)) * ∑ i, |d i|) atTop (𝓝 0) := by
      simpa using ht_sub.mul_const (∑ i, |d i|)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmul_zero) δ hδ
    refine ⟨N, fun r hr => ?_⟩
    rw [Real.dist_eq]
    have h1 := h_abs_sub_p M hA (p + t (φ (ψ r)) • d) p θ
    have h2 : ∑ i, |(p + t (φ (ψ r)) • d) i - p i| = t (φ (ψ r)) * ∑ i, |d i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [abs_mul, abs_of_pos (ht_pos (φ (ψ r)))]
    have h3 : t (φ (ψ r)) * ∑ i, |d i| < δ := by
      have := hN r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ht_pos _).le (Finset.sum_nonneg fun _ _ => abs_nonneg _))] at this
      exact this
    exact (h1.trans_eq h2).trans_lt h3
  have hxstar_A : xstar ∈ argmaxSet M p θ := by
    refine ⟨hxstar_X, ?_⟩
    have hrew : ∀ r, M.lagrangian p (xr (ψ r)) θ =
        h M (p + t (φ (ψ r)) • d) θ + t (φ (ψ r)) * ∑ i, d i * M.g (xr (ψ r)) θ i := fun r => by
      rw [← hxr_eq (ψ r)]; unfold Model.lagrangian
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]; ring
    have hlim2 : Tendsto (fun r => h M (p + t (φ (ψ r)) • d) θ +
        t (φ (ψ r)) * ∑ i, d i * M.g (xr (ψ r)) θ i) atTop (𝓝 (h M p θ)) := by
      simpa using hh_lim.add (ht_sub.mul hdg_lim)
    exact tendsto_nhds_unique hlag_lim (by simpa only [← hrew] using hlim2)
  have hle_r : ∀ r, (h M (p + t (φ (ψ r)) • d) θ - h M p θ) / t (φ (ψ r)) ≤
      -∑ i, d i * M.g (xr (ψ r)) θ i := fun r => by
    have h1 : M.lagrangian p (xr (ψ r)) θ ≤ h M p θ :=
      le_csSup (lagrangian_bddAbove M hA p θ) ⟨xr (ψ r), hxr_X (ψ r), rfl⟩
    have h2 : h M (p + t (φ (ψ r)) • d) θ =
        M.lagrangian p (xr (ψ r)) θ - t (φ (ψ r)) * ∑ i, d i * M.g (xr (ψ r)) θ i := by
      rw [← hxr_eq (ψ r)]; unfold Model.lagrangian
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [div_le_iff₀ (ht_pos (φ (ψ r)))]; linarith
  have hcontra : -∑ i, d i * M.g x₀ θ i + ε ≤ -∑ i, d i * M.g xstar θ i :=
    ge_of_tendsto hdg_lim.neg (Eventually.of_forall fun r => (hφ_ge (ψ r)).trans (hle_r r))
  linarith [hx₀_min xstar hxstar_A]

/-! ### 5. Hilbert-Space Mazur's Lemma for Bounded Sequences in `Lp` -/

private lemma lp_coeFn_sum {α E : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (f : ι → Lp E 2 μ) :
    (↑(∑ j ∈ s, a j • f j) : α → E) =ᵐ[μ] fun x => ∑ j ∈ s, a j • (f j : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • f i) (∑ j ∈ s, a j • f j), Lp.coeFn_smul (a i) (f i), ih] with x hadd hsmul hsum
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul
    rw [hadd, hsmul, hsum, Finset.sum_insert hi]

private lemma exists_convex_tail_tendsto_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : ℕ → H) (B : ℝ) (hB : ∀ n, ‖X n‖ ≤ B) :
    ∃ (v : H) (w : ℕ → H),
      (∀ n, w n ∈ convexHull ℝ {u : H | ∃ j ≥ n, u = X j}) ∧
      Tendsto w atTop (𝓝 v) := by
  let S : ℕ → Set H := fun n => {u | ∃ j ≥ n, u = X j}
  let C : ℕ → Set H := fun n => closure (convexHull ℝ (S n))
  have hC_anti : ∀ {a b}, a ≤ b → C b ⊆ C a := fun hab =>
    closure_mono (convexHull_mono fun u ⟨j, hj, hju⟩ => ⟨j, hab.trans hj, hju⟩)
  have hC_ne : ∀ n, (C n).Nonempty := fun n =>
    ⟨X n, subset_closure (subset_convexHull ℝ (S n) ⟨n, le_rfl, rfl⟩)⟩
  have hC_comp : ∀ n, IsComplete (C n) := fun n => isClosed_closure.isComplete
  have hC_conv : ∀ n, Convex ℝ (C n) := fun n => (convex_convexHull ℝ (S n)).closure
  have hv_ex : ∀ n, ∃ v ∈ C n, ∀ u ∈ C n, ‖v‖ ≤ ‖u‖ := fun n => by
    obtain ⟨v, hvC, hvn⟩ := exists_norm_eq_iInf_of_complete_convex (hC_ne n) (hC_comp n) (hC_conv n) 0
    refine ⟨v, hvC, fun u hu => ?_⟩
    have h1 : ‖v‖ = ⨅ z : C n, ‖(z : H)‖ := by simpa [zero_sub, norm_neg] using hvn
    rw [h1]
    exact ciInf_le (f := fun z : C n => ‖(z : H)‖) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu⟩
  choose vn hvn_C hvn_min using hv_ex
  have hnorm_mono : Monotone (fun n => ‖vn n‖) := fun a b hab =>
    hvn_min a (vn b) (hC_anti hab (hvn_C b))
  have hnorm_bdd : BddAbove (Set.range (fun n => ‖vn n‖)) := by
    refine ⟨B, ?_⟩; rintro _ ⟨n, rfl⟩
    exact (hvn_min n (X n) (subset_closure (subset_convexHull ℝ (S n) ⟨n, le_rfl, rfl⟩))).trans (hB n)
  have hnorm_tend : Tendsto (fun n => ‖vn n‖) atTop (𝓝 (⨆ n, ‖vn n‖)) :=
    tendsto_atTop_ciSup hnorm_mono hnorm_bdd
  have hnorm_sq_tend : Tendsto (fun n => ‖vn n‖ * ‖vn n‖) atTop (𝓝 ((⨆ n, ‖vn n‖) * (⨆ n, ‖vn n‖))) :=
    hnorm_tend.mul hnorm_tend
  have hsq_cauchy : CauchySeq (fun n => ‖vn n‖ * ‖vn n‖) := hnorm_sq_tend.cauchySeq
  have hvn_cauchy : CauchySeq vn := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsq_cauchy (ε * ε / 2) (by positivity)
    refine ⟨N, fun a ha b hb => ?_⟩
    have hstep : ∀ {p q : ℕ}, N ≤ p → p ≤ q → dist (vn p) (vn q) < ε := fun {p q} hp hpq => by
      have hmid : (1 / 2 : ℝ) • vn p + (1 / 2 : ℝ) • vn q ∈ C p :=
        hC_conv p (hvn_C p) (hC_anti hpq (hvn_C q)) (by norm_num) (by norm_num) (by norm_num)
      have hmid_norm : ‖vn p‖ ≤ ‖(1 / 2 : ℝ) • vn p + (1 / 2 : ℝ) • vn q‖ := hvn_min p _ hmid
      have hmid_eq : ‖(1 / 2 : ℝ) • vn p + (1 / 2 : ℝ) • vn q‖ = (1 / 2 : ℝ) * ‖vn p + vn q‖ := by
        rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h2le : 2 * ‖vn p‖ ≤ ‖vn p + vn q‖ := by linarith
      have h4le : 4 * (‖vn p‖ * ‖vn p‖) ≤ ‖vn p + vn q‖ * ‖vn p + vn q‖ := by nlinarith [norm_nonneg (vn p)]
      have hpar := parallelogram_law_with_norm ℝ (vn p) (vn q)
      have hdiff_sq : ‖vn p - vn q‖ * ‖vn p - vn q‖ ≤ 2 * (‖vn q‖ * ‖vn q‖ - ‖vn p‖ * ‖vn p‖) := by linarith
      have hclose := hN q (hp.trans hpq) p hp
      rw [Real.dist_eq, abs_lt] at hclose
      have hlt_sq : ‖vn p - vn q‖ * ‖vn p - vn q‖ < ε * ε := by linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (vn p - vn q)]
    rcases le_total a b with hab | hba
    · exact hstep ha hab
    · rw [dist_comm]; exact hstep hb hba
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete hvn_cauchy
  have hw_ex : ∀ n, ∃ w ∈ convexHull ℝ (S n), dist (vn n) w < 1 / (n + 1 : ℝ) := fun n =>
    Metric.mem_closure_iff.mp (hvn_C n) (1 / (n + 1 : ℝ)) (by positivity)
  choose wn hwn_mem hwn_dist using hw_ex
  have hwn_tend : Tendsto wn atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hv_tend) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : dist (wn n) (vn n) < ε / 2 := by
      rw [dist_comm]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hn) 1)
      exact (hwn_dist n).trans (hle.trans_lt hN₂)
    have h2 : dist (vn n) v < ε / 2 := hN₁ n (le_of_max_le_left hn)
    calc dist (wn n) v ≤ dist (wn n) (vn n) + dist (vn n) v := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact ⟨v, wn, hwn_mem, hwn_tend⟩

/-! ### 6. Existence of a Complementary Fluid Plan for Any Dual Minimizer -/

private lemma exists_fluid_plan_of_minimizer {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (c : Fin m → ℝ)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    {p : Fin m → ℝ} (hp : IsDualMinimizer M c Phat p) :
    ∃ xhat, IsFluidPlan M c Phat p xhat := by
  let μ : Measure Θ := ∑ t : Fin T, Phat t
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hint_g : ∀ {x : Θ → Fin k → ℝ}, Measurable x → (∀ θ, x θ ∈ M.X) →
      ∀ (i : Fin m) (ν : Measure Θ), [IsFiniteMeasure ν] → Integrable (fun θ => M.g (x θ) θ i) ν := by
    intro x hx_m hx_X i ν _
    have hpair : Measurable (fun θ => ((⟨x θ, hx_X θ⟩ : M.X), θ)) :=
      (hx_m.subtype_mk).prodMk measurable_id
    exact Integrable.of_bound
      ((continuous_g_comp M hA.toAssumption1ab hρ i).measurable.comp hpair).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hx_X θ) θ i)]
        exact hA.g_le_one _ (hx_X θ) θ i)
  have hsum_Phat : ∀ {x : Θ → Fin k → ℝ}, Measurable x → (∀ θ, x θ ∈ M.X) →
      ∀ i : Fin m, ∫ θ, M.g (x θ) θ i ∂μ = ∑ t, gammaHat M Phat x t i := fun hx_m hx_X i => by
    dsimp only [μ, gammaHat]
    exact integral_finsetSum_measure fun t _ => hint_g hx_m hx_X i (Phat t)
  -- The achievable set `K ⊆ ℝ^m`
  let K : Set (Fin m → ℝ) :=
    {y | ∃ x : Θ → Fin k → ℝ, Measurable x ∧ (∀ θ, x θ ∈ argmaxSet M p θ) ∧
      (∀ i, ∫ θ, M.g (x θ) θ i ∂μ ≤ y i) ∧
      (∀ i, 0 < p i → ∫ θ, M.g (x θ) θ i ∂μ = y i)}
  -- Convexity of `K`
  have hK_conv : Convex ℝ K := by
    rintro y₁ ⟨x₁, hx₁m, hx₁A, hx₁le, hx₁eq⟩ y₂ ⟨x₂, hx₂m, hx₂A, hx₂le, hx₂eq⟩ a b ha hb hab
    let x : Θ → Fin k → ℝ := fun θ => a • x₁ θ + b • x₂ θ
    have hx_m : Measurable x := (hx₁m.const_smul a).add (hx₂m.const_smul b)
    have hpt : ∀ θ, x θ ∈ argmaxSet M p θ ∧
        (∀ i, M.g (x θ) θ i ≤ a * M.g (x₁ θ) θ i + b * M.g (x₂ θ) θ i) ∧
        (∀ i, 0 < p i → M.g (x θ) θ i = a * M.g (x₁ θ) θ i + b * M.g (x₂ θ) θ i) := fun θ => by
      let w : Fin 2 → ℝ := ![a, b]
      let z : Fin 2 → Fin k → ℝ := ![x₁ θ, x₂ θ]
      have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w j := fun j _ => by fin_cases j <;> assumption
      have hw_sum : ∑ j : Fin 2, w j = 1 := by simp [Fin.sum_univ_two, w, hab]
      have hz : ∀ j ∈ (Finset.univ : Finset (Fin 2)), z j ∈ argmaxSet M p θ := fun j _ => by
        fin_cases j
        · exact hx₁A θ
        · exact hx₂A θ
      have hres := g_sum_eq_of_mem_argmaxSet M q hA hp.1 θ hw_nn hw_sum hz
      simpa [Fin.sum_univ_two, w, z, x] using hres
    refine ⟨x, hx_m, fun θ => (hpt θ).1, fun i => ?_, fun i hi => ?_⟩
    · have hint1 := hint_g hx₁m (fun θ => (hx₁A θ).1) i μ
      have hint2 := hint_g hx₂m (fun θ => (hx₂A θ).1) i μ
      have hint := hint_g hx_m (fun θ => (hpt θ).1.1) i μ
      calc ∫ θ, M.g (x θ) θ i ∂μ
          ≤ ∫ θ, (a * M.g (x₁ θ) θ i + b * M.g (x₂ θ) θ i) ∂μ :=
            integral_mono hint ((hint1.const_mul a).add (hint2.const_mul b)) (fun θ => (hpt θ).2.1 i)
        _ = a * ∫ θ, M.g (x₁ θ) θ i ∂μ + b * ∫ θ, M.g (x₂ θ) θ i ∂μ := by
            rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul, integral_const_mul]
        _ ≤ a * y₁ i + b * y₂ i := add_le_add (mul_le_mul_of_nonneg_left (hx₁le i) ha)
            (mul_le_mul_of_nonneg_left (hx₂le i) hb)
    · have hint1 := hint_g hx₁m (fun θ => (hx₁A θ).1) i μ
      have hint2 := hint_g hx₂m (fun θ => (hx₂A θ).1) i μ
      calc ∫ θ, M.g (x θ) θ i ∂μ
          = ∫ θ, (a * M.g (x₁ θ) θ i + b * M.g (x₂ θ) θ i) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun θ => (hpt θ).2.2 i hi)
        _ = a * ∫ θ, M.g (x₁ θ) θ i ∂μ + b * ∫ θ, M.g (x₂ θ) θ i ∂μ := by
            rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul, integral_const_mul]
        _ = a * y₁ i + b * y₂ i := by rw [hx₁eq i hi, hx₂eq i hi]
  -- Pick a baseline measurable selector `x₀` from `argmaxSet M p`
  obtain ⟨x₀, hx₀_m, hx₀_opt⟩ := exists_measurable_argmax_linear M hA.toAssumption1ab hρ p 0
  have hx₀A : ∀ θ, x₀ θ ∈ argmaxSet M p θ := fun θ => (hx₀_opt θ).1
  -- Step A: `c ∈ closure K` by Hahn-Banach separation + Danskin's theorem
  have hc_clos : c ∈ closure K := by
    by_contra hc_not
    obtain ⟨ℓ, u, hℓc, hℓK⟩ := geometric_hahn_banach_point_closed hK_conv.closure isClosed_closure hc_not
    let d : Fin m → ℝ := fun i => ℓ (Pi.single i 1)
    have hℓ_eq : ∀ z : Fin m → ℝ, ℓ z = ∑ i, d i * z i := fun z => by
      have hz : z = ∑ i : Fin m, z i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      simp [map_sum, map_smul, d, mul_comm]
    -- `p i = 0 → 0 ≤ d i`
    have hd_nn : ∀ i : Fin m, p i = 0 → 0 ≤ d i := fun i hpi0 => by
      by_contra hd_neg; push Not at hd_neg
      let y₀ : Fin m → ℝ := fun j => ∫ θ, M.g (x₀ θ) θ j ∂μ
      have hy₀_mem : ∀ R : ℝ, 0 ≤ R → y₀ + R • Pi.single i (1 : ℝ) ∈ K := fun R hR => by
        refine ⟨x₀, hx₀_m, hx₀A, fun j => ?_, fun j hj => ?_⟩
        · by_cases hji : j = i
          · subst hji; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, y₀]; linarith
          · simp [Pi.single_eq_of_ne hji, y₀]
        · have hji : j ≠ i := fun h => by subst h; linarith
          simp [Pi.single_eq_of_ne hji, y₀]
      set R : ℝ := max 0 ((u - ℓ y₀) / d i + 1)
      have hlt := hℓK (y₀ + R • Pi.single i 1) (subset_closure (hy₀_mem R (le_max_left _ _)))
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hRd : R * d i ≤ (u - ℓ y₀) + d i := by
        have h1 : (u - ℓ y₀) / d i + 1 ≤ R := le_max_right _ _
        have h2 := mul_le_mul_of_nonpos_right h1 hd_neg.le
        rw [add_mul, div_mul_cancel₀ _ hd_neg.ne, one_mul] at h2
        exact h2
      linarith
    -- Pick `t₀ > 0` such that `∀ t ∈ (0, t₀], 0 ≤ p + t • d`
    have ht0_ex : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → 0 ≤ p + t • d := by
      have hcoord : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ p i + t * d i := fun i => by
        by_cases hpi : p i = 0
        · exact ⟨1, zero_lt_one, fun t ht _ => by rw [hpi, zero_add]; exact mul_nonneg ht.le (hd_nn i hpi)⟩
        · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
          by_cases hdi : 0 ≤ d i
          · exact ⟨1, zero_lt_one, fun t ht _ => add_nonneg hpi_pos.le (mul_nonneg ht.le hdi)⟩
          · push Not at hdi
            refine ⟨p i / (-d i), div_pos hpi_pos (neg_pos.mpr hdi), fun t _ htδ => ?_⟩
            have hmul := mul_le_mul_of_nonneg_right htδ (neg_pos.mpr hdi).le
            rw [div_mul_cancel₀ _ (neg_pos.mpr hdi).ne'] at hmul
            linarith
      choose δ hδ_pos hδ_le using hcoord
      by_cases hm0 : (Finset.univ : Finset (Fin m)).Nonempty
      · let t₀ : ℝ := Finset.inf' Finset.univ hm0 δ
        have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff hm0).mpr fun i _ => hδ_pos i
        refine ⟨t₀, ht₀_pos, fun t ht htt₀ i => ?_⟩
        exact hδ_le i t ht (htt₀.trans (Finset.inf'_le δ (Finset.mem_univ i)))
      · refine ⟨1, zero_lt_one, fun t _ _ i => False.elim (hm0 ⟨i, Finset.mem_univ i⟩)⟩
    obtain ⟨t₀, ht₀_pos, ht₀_nn⟩ := ht0_ex
    let tn : ℕ → ℝ := fun n => t₀ / (n + 1 : ℝ)
    have htn_pos : ∀ n, 0 < tn n := fun n => div_pos ht₀_pos (by positivity)
    have htn_le : ∀ n, tn n ≤ t₀ := fun n => div_le_self ht₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htn_zero : Tendsto tn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [tn, div_eq_mul_inv] using h1.const_mul t₀
    -- Measurable minimizer of `d · g(·; θ)` over `A(θ)`
    obtain ⟨xd, hxd_m, hxd_opt⟩ := exists_measurable_argmax_linear M hA.toAssumption1ab hρ p d
    -- Difference quotient of dual ≥ 0 for every `n`
    have hquot_nn : ∀ n, 0 ≤ ∑ i, d i * c i + ∫ θ, (h M (p + tn n • d) θ - h M p θ) / tn n ∂μ := fun n => by
      have hmin := hp.2 (p + tn n • d) (ht₀_nn (tn n) (htn_pos n) (htn_le n))
      have hdiff : dual M c Phat (p + tn n • d) - dual M c Phat p =
          tn n * (∑ i, d i * c i + ∫ θ, (h M (p + tn n • d) θ - h M p θ) / tn n ∂μ) := by
        unfold dual LQ
        have hlin : ∑ i, (p + tn n • d) i * c i - ∑ i, p i * c i = tn n * ∑ i, d i * c i := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hint_p1 : ∀ t, Integrable (fun θ => h M (p + tn n • d) θ) (Phat t) :=
          fun t => integrable_h M hA.toAssumption1ab hρ (p + tn n • d) (Phat t)
        have hint_p : ∀ t, Integrable (fun θ => h M p θ) (Phat t) :=
          fun t => integrable_h M hA.toAssumption1ab hρ p (Phat t)
        have hsum_h : ∑ t, ∫ θ, h M (p + tn n • d) θ ∂Phat t - ∑ t, ∫ θ, h M p θ ∂Phat t =
            tn n * ∫ θ, (h M (p + tn n • d) θ - h M p θ) / tn n ∂μ := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∀ t, ∫ θ, h M (p + tn n • d) θ ∂Phat t - ∫ θ, h M p θ ∂Phat t =
              ∫ θ, (h M (p + tn n • d) θ - h M p θ) ∂Phat t :=
            fun t => (integral_sub (hint_p1 t) (hint_p t)).symm
          simp_rw [h1]
          have hsum_m : ∫ θ, (h M (p + tn n • d) θ - h M p θ) ∂μ =
              ∑ t : Fin T, ∫ θ, (h M (p + tn n • d) θ - h M p θ) ∂Phat t :=
            integral_finsetSum_measure (μ := Phat) (s := Finset.univ)
              (f := fun θ => h M (p + tn n • d) θ - h M p θ) fun t _ => (hint_p1 t).sub (hint_p t)
          rw [← hsum_m, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          exact (mul_div_cancel₀ _ (htn_pos n).ne').symm
        linarith
      have hge0 : 0 ≤ dual M c Phat (p + tn n • d) - dual M c Phat p := sub_nonneg.mpr hmin
      rw [hdiff] at hge0
      exact nonneg_of_mul_nonneg_right hge0 (htn_pos n)
    -- Dominated convergence on `(h(p + tn • d) - h(p)) / tn → -∑ i, d i * g(xd θ; θ)_i`
    have hdom : Tendsto (fun n => ∫ θ, (h M (p + tn n • d) θ - h M p θ) / tn n ∂μ)
        atTop (𝓝 (∫ θ, (-∑ i, d i * M.g (xd θ) θ i) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ∑ i, |d i|) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact (((integrable_h M hA.toAssumption1ab hρ (p + tn n • d) μ).sub
          (integrable_h M hA.toAssumption1ab hρ p μ)).div_const (tn n)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun θ => ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (htn_pos n), div_le_iff₀ (htn_pos n)]
        have h1 := h_abs_sub_p M hA.toAssumption1ab (p + tn n • d) p θ
        have h2 : ∑ i, |(p + tn n • d) i - p i| = (∑ i, |d i|) * tn n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          simp [abs_mul, abs_of_pos (htn_pos n), mul_comm]
        exact h1.trans_eq h2
      · refine Eventually.of_forall fun θ =>
          tendsto_h_diff_quot M hA.toAssumption1ab p d θ (hxd_opt θ).1 (hxd_opt θ).2 htn_pos htn_zero
    have hlim_nn : 0 ≤ ∑ i, d i * c i + ∫ θ, (-∑ i, d i * M.g (xd θ) θ i) ∂μ :=
      ge_of_tendsto (tendsto_const_nhds.add hdom) (Eventually.of_forall hquot_nn)
    let yd : Fin m → ℝ := fun i => ∫ θ, M.g (xd θ) θ i ∂μ
    have hyd_K : yd ∈ K := ⟨xd, hxd_m, fun θ => (hxd_opt θ).1, fun _ => le_rfl, fun _ _ => rfl⟩
    have hint_neg_eq : ∫ θ, (-∑ i, d i * M.g (xd θ) θ i) ∂μ = -∑ i, d i * yd i := by
      rw [integral_neg, integral_finsetSum _ fun i _ => (hint_g hxd_m (fun θ => (hxd_opt θ).1.1) i μ).const_mul (d i)]
      congr 1; refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hint_neg_eq, ← hℓ_eq c, ← hℓ_eq yd] at hlim_nn
    have hlt_yd := hℓK yd (subset_closure hyd_K)
    linarith
  -- Step B: Extract `c ∈ K` from `c ∈ closure K` via Hilbert-space Mazur's lemma in `L²(μ)`
  have hseq : ∀ n : ℕ, ∃ y ∈ K, dist y c < 1 / (n + 1 : ℝ) := fun n => by
    obtain ⟨y, hyK, hdist⟩ := Metric.mem_closure_iff.mp hc_clos (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨y, hyK, by rwa [dist_comm]⟩
  choose yn hyn_K hyn_dist using hseq
  have hyn_tend : Tendsto yn atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hyn_dist n).trans (hle.trans_lt hN)
  choose xn hxn_m hxn_A hxn_le hxn_eq using hyn_K
  let eE := (EuclideanSpace.equiv (Fin k) ℝ).symm
  obtain ⟨r, hr⟩ := hA.isCompact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max r 0
  have hX_norm : ∀ x ∈ M.X, ‖x‖ ≤ R := fun x hx => by
    have h := (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))) hx
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  set R_E : ℝ := ‖(eE : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k))‖ * R
  have hR_E_nn : 0 ≤ R_E := mul_nonneg (norm_nonneg _) (le_max_right r 0)
  have hmemLp : ∀ n, MemLp (fun θ => eE (xn n θ)) 2 μ := fun n =>
    MemLp.of_bound (eE.continuous.measurable.comp (hxn_m n)).aestronglyMeasurable R_E
      (Eventually.of_forall fun θ =>
        ((eE : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).le_opNorm (xn n θ)).trans
          (mul_le_mul_of_nonneg_left (hX_norm _ (hxn_A n θ).1) (norm_nonneg _)))
  let Xlp : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 μ := fun n => (hmemLp n).toLp (fun θ => eE (xn n θ))
  set B : ℝ := ((μ Set.univ) ^ ((2 : ENNReal).toReal⁻¹) * ENNReal.ofReal R_E).toReal
  have hXlp_bdd : ∀ n, ‖Xlp n‖ ≤ B := fun n => by
    rw [Lp.norm_def]
    have hle : eLpNorm (Xlp n : Θ → EuclideanSpace ℝ (Fin k)) 2 μ ≤
        (μ Set.univ) ^ ((2 : ENNReal).toReal⁻¹) * ENNReal.ofReal R_E := by
      have hae : (Xlp n : Θ → EuclideanSpace ℝ (Fin k)) =ᵐ[μ] fun θ => eE (xn n θ) :=
        MemLp.coeFn_toLp (hmemLp n)
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_le_of_ae_bound (Eventually.of_forall fun θ =>
        ((eE : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).le_opNorm (xn n θ)).trans
          (mul_le_mul_of_nonneg_left (hX_norm _ (hxn_A n θ).1) (norm_nonneg _)))
    have hne_top : (μ Set.univ) ^ ((2 : ENNReal).toReal⁻¹) * ENNReal.ofReal R_E ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _))
        ENNReal.ofReal_ne_top
    exact ENNReal.toReal_mono hne_top hle
  obtain ⟨v, wlp, hwlp_mem, hwlp_tend⟩ := exists_convex_tail_tendsto_hilbert Xlp B hXlp_bdd
  -- Unpack each `wlp n` as an explicit finite convex combination of `xn j` (`j ≥ n`)
  have hw_unpack : ∀ n : ℕ, ∃ (W : Θ → Fin k → ℝ),
      Measurable W ∧ (∀ θ, W θ ∈ argmaxSet M p θ) ∧
      ((fun θ => eE (W θ)) =ᵐ[μ] (wlp n : Θ → EuclideanSpace ℝ (Fin k))) ∧
      (∀ i, ∫ θ, M.g (W θ) θ i ∂μ ≤ ⨆ j : {j : ℕ // n ≤ j}, yn j.1 i) ∧
      (∀ i, 0 < p i → ⨅ j : {j : ℕ // n ≤ j}, yn j.1 i ≤ ∫ θ, M.g (W θ) θ i ∂μ) := by
    intro n
    have hmem := hwlp_mem n
    rw [convexHull_eq] at hmem
    obtain ⟨ι, s, a, z, ha_nn, ha_sum, hz_mem, hcm⟩ := hmem
    have hidx : ∀ j ∈ s, ∃ idx ≥ n, z j = Xlp idx := fun j hj => hz_mem j hj
    classical
    let idx : ι → ℕ := fun j => if h : j ∈ s then (hidx j h).choose else n
    have hidx_ge : ∀ j ∈ s, n ≤ idx j := fun j hj => by simp only [idx, hj, ↓reduceDIte]; exact (hidx j hj).choose_spec.1
    have hidx_eq : ∀ j ∈ s, z j = Xlp (idx j) := fun j hj => by simp only [idx, hj, ↓reduceDIte]; exact (hidx j hj).choose_spec.2
    let W : Θ → Fin k → ℝ := fun θ => ∑ j ∈ s, a j • xn (idx j) θ
    have hW_m : Measurable W := Finset.measurable_sum s fun j _ => (hxn_m (idx j)).const_smul (a j)
    have hW_prop : ∀ θ, W θ ∈ argmaxSet M p θ ∧
        (∀ i, M.g (W θ) θ i ≤ ∑ j ∈ s, a j * M.g (xn (idx j) θ) θ i) ∧
        (∀ i, 0 < p i → M.g (W θ) θ i = ∑ j ∈ s, a j * M.g (xn (idx j) θ) θ i) := fun θ =>
      g_sum_eq_of_mem_argmaxSet M q hA hp.1 θ ha_nn ha_sum (fun j _ => hxn_A (idx j) θ)
    have hW_ae : (fun θ => eE (W θ)) =ᵐ[μ] (wlp n : Θ → EuclideanSpace ℝ (Fin k)) := by
      have hw_eq : wlp n = ∑ j ∈ s, a j • Xlp (idx j) := by
        rw [← hcm, Finset.centerMass_eq_of_sum_1 s z ha_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [hidx_eq j hj]
      rw [hw_eq]
      have hsum_ae := lp_coeFn_sum s a (fun j => Xlp (idx j))
      have hfin_ae : ∀ᵐ θ ∂μ, ∀ j ∈ s, (Xlp (idx j) : Θ → EuclideanSpace ℝ (Fin k)) θ = eE (xn (idx j) θ) :=
        (ae_ball_iff (Finset.countable_toSet s)).mpr fun j _ => MemLp.coeFn_toLp (hmemLp (idx j))
      filter_upwards [hsum_ae, hfin_ae] with θ h1 h2
      rw [h1]; dsimp only [W]; rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => by rw [map_smul, h2 j hj]
    have hbdd_above : ∀ i, BddAbove (Set.range (fun j : {j : ℕ // n ≤ j} => yn j.1 i)) := fun i => by
      refine ⟨c i + 1, ?_⟩; rintro _ ⟨⟨j, _⟩, rfl⟩
      have h1 : |yn j i - c i| < 1 := by
        have hlt := (dist_le_pi_dist (yn j) c i).trans_lt (hyn_dist j)
        have hle1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
        rw [Real.dist_eq] at hlt; linarith
      linarith [(abs_lt.mp h1).2]
    have hbdd_below : ∀ i, BddBelow (Set.range (fun j : {j : ℕ // n ≤ j} => yn j.1 i)) := fun i => by
      refine ⟨c i - 1, ?_⟩; rintro _ ⟨⟨j, _⟩, rfl⟩
      have h1 : |yn j i - c i| < 1 := by
        have hlt := (dist_le_pi_dist (yn j) c i).trans_lt (hyn_dist j)
        have hle1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
        rw [Real.dist_eq] at hlt; linarith
      linarith [(abs_lt.mp h1).1]
    refine ⟨W, hW_m, fun θ => (hW_prop θ).1, hW_ae, fun i => ?_, fun i hi => ?_⟩
    · have hint_W := hint_g hW_m (fun θ => (hW_prop θ).1.1) i μ
      have hint_j : ∀ j ∈ s, Integrable (fun θ => a j * M.g (xn (idx j) θ) θ i) μ := fun j _ =>
        (hint_g (hxn_m (idx j)) (fun θ => (hxn_A (idx j) θ).1) i μ).const_mul (a j)
      calc ∫ θ, M.g (W θ) θ i ∂μ
          ≤ ∫ θ, (∑ j ∈ s, a j * M.g (xn (idx j) θ) θ i) ∂μ :=
            integral_mono hint_W (integrable_finsetSum s hint_j) (fun θ => (hW_prop θ).2.1 i)
        _ = ∑ j ∈ s, a j * ∫ θ, M.g (xn (idx j) θ) θ i ∂μ := by
            rw [integral_finsetSum s hint_j]
            refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        _ ≤ ∑ j ∈ s, a j * yn (idx j) i :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hxn_le (idx j) i) (ha_nn j hj)
        _ ≤ ∑ j ∈ s, a j * (⨆ r : {r : ℕ // n ≤ r}, yn r.1 i) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (le_ciSup (hbdd_above i) ⟨idx j, hidx_ge j hj⟩) (ha_nn j hj)
        _ = ⨆ r : {r : ℕ // n ≤ r}, yn r.1 i := by rw [← Finset.sum_mul, ha_sum, one_mul]
    · have hint_j : ∀ j ∈ s, Integrable (fun θ => a j * M.g (xn (idx j) θ) θ i) μ := fun j _ =>
        (hint_g (hxn_m (idx j)) (fun θ => (hxn_A (idx j) θ).1) i μ).const_mul (a j)
      calc ⨅ r : {r : ℕ // n ≤ r}, yn r.1 i
          = ∑ j ∈ s, a j * (⨅ r : {r : ℕ // n ≤ r}, yn r.1 i) := by rw [← Finset.sum_mul, ha_sum, one_mul]
        _ ≤ ∑ j ∈ s, a j * yn (idx j) i :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (ciInf_le (hbdd_below i) ⟨idx j, hidx_ge j hj⟩) (ha_nn j hj)
        _ = ∑ j ∈ s, a j * ∫ θ, M.g (xn (idx j) θ) θ i ∂μ :=
            Finset.sum_congr rfl fun j _ => by rw [hxn_eq (idx j) i hi]
        _ = ∫ θ, (∑ j ∈ s, a j * M.g (xn (idx j) θ) θ i) ∂μ := by
            rw [integral_finsetSum s hint_j]
            refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        _ = ∫ θ, M.g (W θ) θ i ∂μ :=
            integral_congr_ae (Eventually.of_forall fun θ => ((hW_prop θ).2.2 i hi).symm)
  choose Wn hWn_m hWn_A hWn_ae hWn_sup hWn_inf using hw_unpack
  -- Extract an a.e.-convergent subsequence from `wlp → v` in `Lp`
  have hmeas_conv : TendstoInMeasure μ (fun n => (wlp n : Θ → EuclideanSpace ℝ (Fin k))) atTop
      (v : Θ → EuclideanSpace ℝ (Fin k)) :=
    tendstoInMeasure_of_tendsto_Lp hwlp_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  -- Build a strictly measurable representative `v_meas` of `v` in `Fin k → ℝ`
  let v_E_meas : Θ → EuclideanSpace ℝ (Fin k) := (Lp.aestronglyMeasurable v).mk (v : Θ → EuclideanSpace ℝ (Fin k))
  have hv_E_m : Measurable v_E_meas := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hv_E_ae : (v : Θ → EuclideanSpace ℝ (Fin k)) =ᵐ[μ] v_E_meas := (Lp.aestronglyMeasurable v).ae_eq_mk
  let v_meas : Θ → Fin k → ℝ := fun θ => (EuclideanSpace.equiv (Fin k) ℝ) (v_E_meas θ)
  have hv_m : Measurable v_meas := (EuclideanSpace.equiv (Fin k) ℝ).continuous.measurable.comp hv_E_m
  -- Measurability of `E := {θ | v_meas θ ∈ argmaxSet M p θ}`
  let E : Set Θ := {θ | v_meas θ ∈ argmaxSet M p θ}
  have hE_meas : MeasurableSet E := by
    have hX_meas : MeasurableSet (v_meas ⁻¹' M.X) := hA.isCompact_X.isClosed.measurableSet.preimage hv_m
    classical
    let v_clamp_raw : Θ → Fin k → ℝ := fun θ => if v_meas θ ∈ M.X then v_meas θ else 0
    have hv_clamp_raw_mem : ∀ θ, v_clamp_raw θ ∈ M.X := fun θ => by
      dsimp only [v_clamp_raw]; split_ifs with h
      · exact h
      · exact hA.zero_mem
    let v_clamp : Θ → M.X := fun θ => ⟨v_clamp_raw θ, hv_clamp_raw_mem θ⟩
    have hv_clamp_m : Measurable v_clamp :=
      (Measurable.ite hX_meas hv_m measurable_const).subtype_mk
    have hlag_m : Measurable (fun θ => M.lagrangian p (v_clamp θ).1 θ) :=
      (continuous_lagrangian_comp M hA.toAssumption1ab hρ p).measurable.comp (hv_clamp_m.prodMk measurable_id)
    have hh_m : Measurable (fun θ => h M p θ) := (continuous_h_theta M hA.toAssumption1ab hρ p).measurable
    have hE_eq : E = (v_meas ⁻¹' M.X) ∩ {θ | M.lagrangian p (v_clamp θ).1 θ = h M p θ} := by
      ext θ; simp only [E, argmaxSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, v_clamp, v_clamp_raw]
      by_cases hx : v_meas θ ∈ M.X <;> simp [hx]
    rw [hE_eq]
    exact hX_meas.inter (measurableSet_eq_fun hlag_m hh_m)
  -- Define `xhat` piecewise on `E`
  classical
  let xhat : Θ → Fin k → ℝ := fun θ => if θ ∈ E then v_meas θ else x₀ θ
  have hxhat_m : Measurable xhat := Measurable.ite hE_meas hv_m hx₀_m
  have hxhat_A : ∀ θ, xhat θ ∈ argmaxSet M p θ := fun θ => by
    dsimp only [xhat]; split_ifs with hE
    · exact hE
    · exact hx₀A θ
  -- Show `Wn (ns r) θ → xhat θ` `μ`-a.e.
  have hWn_tend_ae : ∀ᵐ θ ∂μ, Tendsto (fun r => Wn (ns r) θ) atTop (𝓝 (xhat θ)) := by
    have hall_ae : ∀ᵐ θ ∂μ, ∀ r, eE (Wn (ns r) θ) = (wlp (ns r) : Θ → EuclideanSpace ℝ (Fin k)) θ :=
      ae_all_iff.mpr fun r => hWn_ae (ns r)
    filter_upwards [hall_ae, hns_ae, hv_E_ae] with θ hW_eq hlim hv_eq
    have hlim_E : Tendsto (fun r => eE (Wn (ns r) θ)) atTop (𝓝 (v_E_meas θ)) := by
      rw [← hv_eq]; simpa only [hW_eq] using hlim
    have hlim_k : Tendsto (fun r => Wn (ns r) θ) atTop (𝓝 (v_meas θ)) := by
      have h1 := ((EuclideanSpace.equiv (Fin k) ℝ).continuous.continuousAt.tendsto).comp hlim_E
      exact h1.congr fun r => (EuclideanSpace.equiv (Fin k) ℝ).apply_symm_apply (Wn (ns r) θ)
    have hv_in_A : v_meas θ ∈ argmaxSet M p θ :=
      (isCompact_argmaxSet M hA.toAssumption1ab p θ).isClosed.isSeqClosed (fun r => hWn_A (ns r) θ) hlim_k
    have hxhat_eq : xhat θ = v_meas θ := by simp [xhat, E, hv_in_A]
    rwa [hxhat_eq]
  -- Dominated convergence for `g_i(Wn (ns r) θ; θ) → g_i(xhat θ; θ)`
  have hg_tend : ∀ i : Fin m,
      Tendsto (fun r => ∫ θ, M.g (Wn (ns r) θ) θ i ∂μ) atTop (𝓝 (∫ θ, M.g (xhat θ) θ i ∂μ)) := fun i => by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro r; exact (hint_g (hWn_m (ns r)) (fun θ => (hWn_A (ns r) θ).1) i μ).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun θ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hWn_A (ns r) θ).1 θ i)]
      exact hA.g_le_one _ (hWn_A (ns r) θ).1 θ i
    · filter_upwards [hWn_tend_ae] with θ hlim
      exact ((hA.continuousOn_g θ i) (xhat θ) (hxhat_A θ).1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun r => (hWn_A (ns r) θ).1))
  -- Tail sup and tail inf of `yn · i` both converge to `c i`
  have hsup_tend : ∀ i : Fin m,
      Tendsto (fun r => ⨆ j : {j : ℕ // ns r ≤ j}, yn j.1 i) atTop (𝓝 (c i)) := fun i => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ((continuous_apply i).continuousAt.tendsto.comp hyn_tend)) (ε / 2) (half_pos hε)
    dsimp only [Function.comp_apply] at hN
    refine ⟨N, fun r hr => ?_⟩
    have hns_ge : N ≤ ns r := hr.trans (hns_mono.id_le r)
    have hbdd : BddAbove (Set.range (fun j : {j : ℕ // ns r ≤ j} => yn j.1 i)) := by
      refine ⟨c i + ε / 2, ?_⟩; rintro _ ⟨⟨j, hj⟩, rfl⟩
      have h1 := hN j (hns_ge.trans hj); rw [Real.dist_eq, abs_lt] at h1; linarith
    have hle : ⨆ j : {j : ℕ // ns r ≤ j}, yn j.1 i ≤ c i + ε / 2 :=
      ciSup_le fun ⟨j, hj⟩ => by have h1 := hN j (hns_ge.trans hj); rw [Real.dist_eq, abs_lt] at h1; linarith
    have hge : c i - ε / 2 ≤ ⨆ j : {j : ℕ // ns r ≤ j}, yn j.1 i := by
      have h1 := hN (ns r) hns_ge; rw [Real.dist_eq, abs_lt] at h1
      exact (by linarith : c i - ε / 2 ≤ yn (ns r) i).trans (le_ciSup hbdd ⟨ns r, le_rfl⟩)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hinf_tend : ∀ i : Fin m,
      Tendsto (fun r => ⨅ j : {j : ℕ // ns r ≤ j}, yn j.1 i) atTop (𝓝 (c i)) := fun i => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ((continuous_apply i).continuousAt.tendsto.comp hyn_tend)) (ε / 2) (half_pos hε)
    dsimp only [Function.comp_apply] at hN
    refine ⟨N, fun r hr => ?_⟩
    have hns_ge : N ≤ ns r := hr.trans (hns_mono.id_le r)
    have hbdd : BddBelow (Set.range (fun j : {j : ℕ // ns r ≤ j} => yn j.1 i)) := by
      refine ⟨c i - ε / 2, ?_⟩; rintro _ ⟨⟨j, hj⟩, rfl⟩
      have h1 := hN j (hns_ge.trans hj); rw [Real.dist_eq, abs_lt] at h1; linarith
    have hge : c i - ε / 2 ≤ ⨅ j : {j : ℕ // ns r ≤ j}, yn j.1 i :=
      le_ciInf fun ⟨j, hj⟩ => by have h1 := hN j (hns_ge.trans hj); rw [Real.dist_eq, abs_lt] at h1; linarith
    have hle : ⨅ j : {j : ℕ // ns r ≤ j}, yn j.1 i ≤ c i + ε / 2 := by
      have h1 := hN (ns r) hns_ge; rw [Real.dist_eq, abs_lt] at h1
      exact (ciInf_le hbdd ⟨ns r, le_rfl⟩).trans (by linarith)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hbud_μ : ∀ i : Fin m, ∫ θ, M.g (xhat θ) θ i ∂μ ≤ c i := fun i =>
    le_of_tendsto_of_tendsto (hg_tend i) (hsup_tend i) (Eventually.of_forall fun r => hWn_sup (ns r) i)
  have heq_μ : ∀ i : Fin m, 0 < p i → ∫ θ, M.g (xhat θ) θ i ∂μ = c i := fun i hi =>
    le_antisymm (hbud_μ i)
      (le_of_tendsto_of_tendsto (hinf_tend i) (hg_tend i) (Eventually.of_forall fun r => hWn_inf (ns r) i hi))
  refine ⟨xhat, hp.1, hxhat_m, fun θ => (hxhat_A θ).1,
    fun θ => ((mem_argmaxSet_iff M hA.toAssumption1ab p θ (xhat θ)).mp (hxhat_A θ)).2,
    fun i => ?_, ?_⟩
  · rw [← hsum_Phat hxhat_m (fun θ => (hxhat_A θ).1) i]; exact hbud_μ i
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      rw [← hsum_Phat hxhat_m (fun θ => (hxhat_A θ).1) i, heq_μ i hpos, sub_self, mul_zero]

end OnlineWassPortFluid

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (_hT : 0 < T) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    (∃ p, IsDualMinimizer M c Phat p) ∧
      ∀ p, IsDualMinimizer M c Phat p → ∃ xhat, IsFluidPlan M c Phat p xhat :=
  ⟨OnlineWassPortFluid.exists_dual_minimizer M q hA hρ hf0 c hc Phat,
   fun _ hp => OnlineWassPortFluid.exists_fluid_plan_of_minimizer M q hA hρ c Phat hp⟩
