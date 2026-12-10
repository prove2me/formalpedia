-- Prove2me | solution 1 for OnlineWass.exists_tieBreak
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:49:43.842843+00:00
-- url     : https://prove2.me/submissions/9e6c150b-a258-4b32-8a96-fa02536e273f

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd

open Set Filter MeasureTheory
open scoped Topology

namespace OnlineWassPortTieBreak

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
  · subst hij
    simp only [splitLeft, Function.update_self, mem_Icc] at hxi
    exact ⟨hxi.1, by linarith⟩
  · simpa [splitLeft, Function.update_of_ne hij] using hxi

private lemma coordBoxSet_splitRight_subset {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet (splitRight j b) ⊆ coordBoxSet b := by
  intro x hx i _
  have hxi := hx i (mem_univ i)
  by_cases hij : i = j
  · subst hij
    simp only [splitRight, Function.update_self, mem_Icc] at hxi
    exact ⟨by linarith, hxi.2⟩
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

/-! ### 2. Application to Lagrangian maximizers -/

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

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]
    intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

end OnlineWassPortTieBreak

open OnlineWass

theorem solution {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    ∃ sel, IsTieBreak M sel := by
  have : SecondCountableTopology Θ := OnlineWassPortTieBreak.secondCountable_of_distEqRho M hA hρ
  obtain ⟨r, hr⟩ := hA.isCompact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max r 0
  have hR_pos : 0 ≤ R := le_max_right r 0
  have hX_ball : M.X ⊆ Metric.closedBall (0 : Fin k → ℝ) R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))
  have hX_box : ∀ x ∈ M.X, ∀ j : Fin k, x j ∈ Set.Icc (-R) R := by
    intro x hx j
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hX_ball hx
    have hle := (norm_le_pi_norm x j).trans hnorm
    rw [Real.norm_eq_abs, abs_le] at hle
    exact hle
  have hcont_lag : ∀ (y : (Fin m → ℝ) × Θ), ContinuousOn (fun x => M.lagrangian y.1 x y.2) M.X := fun ⟨p, θ⟩ =>
    (hA.continuousOn_f θ).sub (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hA.continuousOn_g θ i))
  have hmeas_ne : ∀ (a b : Fin k → ℝ),
      MeasurableSet {y : (Fin m → ℝ) × Θ | (M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j)).Nonempty} := by
    intro a b
    by_cases hne : (M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j)).Nonempty
    · have : {y : (Fin m → ℝ) × Θ | (M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j)).Nonempty} = Set.univ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hne
      rw [this]; exact MeasurableSet.univ
    · have : {y : (Fin m → ℝ) × Θ | (M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j)).Nonempty} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hne
      rw [this]; exact MeasurableSet.empty
  have hmeas_val : ∀ (a b : Fin k → ℝ),
      Measurable fun y : (Fin m → ℝ) × Θ =>
        sSup ((fun x => M.lagrangian y.1 x y.2) '' (M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j))) := by
    intro a b
    set K : Set (Fin k → ℝ) := M.X ∩ Set.univ.pi fun j => Set.Icc (a j) (b j)
    by_cases hne : K.Nonempty
    · refine Continuous.measurable ?_
      rw [Metric.continuous_iff]
      intro ⟨p, θ⟩ ε hε
      set L : ℝ := 1 + (∑ i : Fin m, |p i|) + (m : ℝ)
      have hL_pos : 0 < L := by
        have h1 : 0 ≤ ∑ i : Fin m, |p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        dsimp [L]; linarith
      refine ⟨ε / (L + 1), by positivity, fun ⟨p', θ'⟩ hlt => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hlt
      have hpt : ∀ x ∈ K, |M.lagrangian p' x θ' - M.lagrangian p x θ| ≤ L * max (dist p' p) (dist θ' θ) := by
        intro x hx
        have hxX : x ∈ M.X := hx.1
        obtain ⟨hf, hg⟩ := OnlineWassPortTieBreak.dist_f_g_le M hA hρ hxX θ' θ
        have hdiff : M.lagrangian p' x θ' - M.lagrangian p x θ =
            (M.f x θ' - M.f x θ) - ∑ i, ((p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i)) := by
          unfold Model.lagrangian
          rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hdiff]
        have hterm : ∀ i : Fin m, |(p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i)| ≤
            dist p' p + |p i| * dist θ' θ := fun i => by
          have h1 : |(p' i - p i) * M.g x θ' i| ≤ dist p' p := by
            rw [abs_mul, abs_of_nonneg (hA.g_nonneg x hxX θ' i)]
            have hpi : |p' i - p i| ≤ dist p' p := by
              rw [← Real.dist_eq]; exact dist_le_pi_dist p' p i
            have hg1 : M.g x θ' i ≤ 1 := hA.g_le_one x hxX θ' i
            nlinarith [abs_nonneg (p' i - p i), hA.g_nonneg x hxX θ' i]
          have h2 : |p i * (M.g x θ' i - M.g x θ i)| ≤ |p i| * dist θ' θ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        have hsum_le : |∑ i, ((p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i))| ≤
            (m : ℝ) * dist p' p + (∑ i, |p i|) * dist θ' θ := by
          calc |∑ i, ((p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i))|
              ≤ ∑ i, |(p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, (dist p' p + |p i| * dist θ' θ) := Finset.sum_le_sum fun i _ => hterm i
            _ = (m : ℝ) * dist p' p + (∑ i, |p i|) * dist θ' θ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, ← Finset.sum_mul]
        have hmax1 : dist p' p ≤ max (dist p' p) (dist θ' θ) := le_max_left _ _
        have hmax2 : dist θ' θ ≤ max (dist p' p) (dist θ' θ) := le_max_right _ _
        have h1 : |(M.f x θ' - M.f x θ) - ∑ i, ((p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i))| ≤
            dist θ' θ + (m : ℝ) * dist p' p + (∑ i, |p i|) * dist θ' θ := by
          linarith [abs_sub (M.f x θ' - M.f x θ) (∑ i, ((p' i - p i) * M.g x θ' i + p i * (M.g x θ' i - M.g x θ i)))]
        have hsum_nn : 0 ≤ ∑ i : Fin m, |p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        dsimp [L]; nlinarith
      have hbdd : ∀ (q : Fin m → ℝ) (η : Θ), BddAbove ((fun x => M.lagrangian q x η) '' K) := fun q η => by
        refine ⟨1 + ∑ i, |q i|, ?_⟩
        rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
        have hf1 : M.f x η ≤ 1 := (abs_le.mp (hA.abs_f_le x hx.1 η)).2
        have hg_le : -(∑ i, |q i|) ≤ ∑ i, q i * M.g x η i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : -|q i| ≤ q i := neg_abs_le (q i)
          have h2 : 0 ≤ M.g x η i := hA.g_nonneg x hx.1 η i
          have h3 : M.g x η i ≤ 1 := hA.g_le_one x hx.1 η i
          nlinarith [abs_nonneg (q i)]
        linarith
      have h1 : sSup ((fun x => M.lagrangian p' x θ') '' K) - sSup ((fun x => M.lagrangian p x θ) '' K) ≤
          L * max (dist p' p) (dist θ' θ) := by
        have hle : sSup ((fun x => M.lagrangian p' x θ') '' K) ≤
            sSup ((fun x => M.lagrangian p x θ) '' K) + L * max (dist p' p) (dist θ' θ) := by
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [le_csSup (hbdd p θ) ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).2]
        linarith
      have h2 : sSup ((fun x => M.lagrangian p x θ) '' K) - sSup ((fun x => M.lagrangian p' x θ') '' K) ≤
          L * max (dist p' p) (dist θ' θ) := by
        have hle : sSup ((fun x => M.lagrangian p x θ) '' K) ≤
            sSup ((fun x => M.lagrangian p' x θ') '' K) + L * max (dist p' p) (dist θ' θ) := by
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [le_csSup (hbdd p' θ') ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).1]
        linarith
      rw [Real.dist_eq, abs_lt]
      have hmax_lt : max (dist p' p) (dist θ' θ) < ε / (L + 1) := max_lt hlt.1 hlt.2
      have hbound : L * max (dist p' p) (dist θ' θ) < ε := by
        calc L * max (dist p' p) (dist θ' θ)
            ≤ (L + 1) * max (dist p' p) (dist θ' θ) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left dist_nonneg)
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hmax_lt (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      constructor <;> linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : (fun y : (Fin m → ℝ) × Θ => sSup ((fun x => M.lagrangian y.1 x y.2) '' K)) = fun _ => 0 := by
        ext y; simp [hne]
      rw [this]; exact measurable_const
  obtain ⟨s, hs_meas, hs_opt⟩ :=
    OnlineWassPortTieBreak.exists_measurable_argmax_compact_box hR_pos
      (fun _ => ⟨0, hA.zero_mem⟩) (fun _ => hA.isCompact_X) (fun _ => hX_box)
      hcont_lag hmeas_ne hmeas_val
  refine ⟨Function.curry s, ?_⟩
  exact
    { measurable := by simpa [Function.uncurry_curry] using hs_meas
      mem := fun p _ θ => (hs_opt (p, θ)).1
      isMaxOn := fun p _ θ x hx => (hs_opt (p, θ)).2 x hx }
