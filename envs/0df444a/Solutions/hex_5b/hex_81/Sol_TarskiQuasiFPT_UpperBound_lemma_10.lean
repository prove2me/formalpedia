-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:14:55.409158+00:00
-- url     : https://prove2.me/submissions/e2a49e87-bbe9-41a3-a573-6994d2aa907c

import Mathlib
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open TarskiQuasiFPT.UpperBound

namespace TQC

variable {n k : ℕ}

theorem le_Js [NeZero n] {Q : QASet n k} {s : Slice n k} {y : Point n k}
    (hy : IsPostfixed Q s y) : y ≤ Js Q s := by
  unfold Js
  exact Finset.le_sup (f := id) (by simpa using hy)

theorem Js_le [NeZero n] {Q : QASet n k} {s : Slice n k} {x : Point n k}
    (h : ∀ y, IsPostfixed Q s y → y ≤ x) : Js Q s ≤ x := by
  unfold Js
  exact Finset.sup_le fun y hy => h y (by simpa using hy)

theorem Ms_le [NeZero n] {Q : QASet n k} {s : Slice n k} {y : Point n k}
    (hy : IsPrefixed Q s y) : Ms Q s ≤ y := by
  unfold Ms
  exact Finset.inf_le (f := id) (by simpa using hy)

theorem le_Ms [NeZero n] {Q : QASet n k} {s : Slice n k} {x : Point n k}
    (h : ∀ y, IsPrefixed Q s y → x ≤ y) : x ≤ Ms Q s := by
  unfold Ms
  exact Finset.le_inf fun y hy => h y (by simpa using hy)

theorem post_sup [NeZero n] {Q : QASet n k} {s : Slice n k} {a b : Point n k}
    (ha : IsPostfixed Q s a) (hb : IsPostfixed Q s b) : IsPostfixed Q s (a ⊔ b) := by
  constructor
  · intro i c hc
    have h1 := ha.1 i c hc
    have h2 := hb.1 i c hc
    simp [Pi.sup_apply, h1, h2]
  · intro h hm hc i hi
    have h1 := ha.2 h hm hc i hi
    have h2 := hb.2 h hm hc i hi
    have h3 := (hm (show a ≤ a ⊔ b from le_sup_left)).1 i
    have h4 := (hm (show b ≤ a ⊔ b from le_sup_right)).1 i
    exact sup_le (le_trans h1 h3) (le_trans h2 h4)

theorem pre_inf [NeZero n] {Q : QASet n k} {s : Slice n k} {a b : Point n k}
    (ha : IsPrefixed Q s a) (hb : IsPrefixed Q s b) : IsPrefixed Q s (a ⊓ b) := by
  constructor
  · intro i c hc
    have h1 := ha.1 i c hc
    have h2 := hb.1 i c hc
    simp [Pi.inf_apply, h1, h2]
  · intro h hm hc i hi
    have h1 := ha.2 h hm hc i hi
    have h2 := hb.2 h hm hc i hi
    have h3 := (hm (show a ⊓ b ≤ a from inf_le_left)).1 i
    have h4 := (hm (show a ⊓ b ≤ b from inf_le_right)).1 i
    exact le_inf (le_trans h3 h1) (le_trans h4 h2)

theorem post_lo [NeZero n] (Q : QASet n k) (s : Slice n k) :
    IsPostfixed Q s (fun i => (s i).getD ⊥) := by
  refine ⟨?_, ?_⟩
  · intro i a hs; simp [hs]
  · intro h hm hc i hs; simp [hs]

theorem pre_hi [NeZero n] (Q : QASet n k) (s : Slice n k) :
    IsPrefixed Q s (fun i => (s i).getD ⊤) := by
  refine ⟨?_, ?_⟩
  · intro i a hs; simp [hs]
  · intro h hm hc i hs; simp [hs]

theorem post_Js [NeZero n] (Q : QASet n k) (s : Slice n k) : IsPostfixed Q s (Js Q s) := by
  classical
  unfold Js
  set S := Finset.univ.filter fun y => IsPostfixed Q s y with hS
  have hmem : ∀ y, y ∈ S ↔ IsPostfixed Q s y := by intro y; simp [hS]
  have hne : S.Nonempty := ⟨_, (hmem _).2 (post_lo Q s)⟩
  rw [← Finset.sup'_eq_sup hne]
  exact Finset.sup'_mem {y | IsPostfixed Q s y} (fun a ha b hb => post_sup ha hb) S hne id
    (fun y hy => (hmem y).1 hy)

theorem pre_Ms [NeZero n] (Q : QASet n k) (s : Slice n k) : IsPrefixed Q s (Ms Q s) := by
  classical
  unfold Ms
  set S := Finset.univ.filter fun y => IsPrefixed Q s y with hS
  have hmem : ∀ y, y ∈ S ↔ IsPrefixed Q s y := by intro y; simp [hS]
  have hne : S.Nonempty := ⟨_, (hmem _).2 (pre_hi Q s)⟩
  rw [← Finset.inf'_eq_inf hne]
  exact Finset.inf'_mem {y | IsPrefixed Q s y} (fun a ha b hb => pre_inf ha hb) S hne id
    (fun y hy => (hmem y).1 hy)

/-- the slice map `f_s` of a function `h` -/
def sliceMap (h : Point n k → Point n k × Label) (s : Slice n k) (z : Point n k) : Point n k :=
  fun i => match s i with
    | none => (h z).1 i
    | some a => a

theorem sliceMap_mono {h : Point n k → Point n k × Label} (hh : Monotone h) (s : Slice n k) :
    Monotone (sliceMap h s) := by
  intro a b hab i
  simp only [sliceMap]
  cases s i with
  | none => exact (hh hab).1 i
  | some a => exact le_rfl

theorem sliceMap_in (h : Point n k → Point n k × Label) (s : Slice n k) (z : Point n k) :
    InSlice s (sliceMap h s z) := by
  intro i a hi; simp [sliceMap, hi]

theorem fixed_of_sliceMap {h : Point n k → Point n k × Label} {s : Slice n k} {z : Point n k}
    (hz : sliceMap h s z = z) : IsSliceFixed h s z := by
  intro i hi
  have := congrFun hz i
  simpa [sliceMap, hi] using this

/-- every postfixed point lies below every slice fixed point of a safe consistent function -/
theorem post_le_fixed {Q : QASet n k} {h : Point n k → Point n k × Label} (hh : IsSafe h)
    (hhQ : Consistent h Q) {s : Slice n k} {x : Point n k} (hx : InSlice s x)
    (hfx : IsSliceFixed h s x) {y : Point n k} (hy : IsPostfixed Q s y) : y ≤ x := by
  classical
  set F := sliceMap h s with hF
  have Fmono : Monotone F := sliceMap_mono hh.1 s
  have hyF : y ≤ F y := by
    intro i
    simp only [hF, sliceMap]
    cases hsi : s i with
    | none => exact hy.2 h hh.1 hhQ i hsi
    | some a => exact le_of_eq (hy.1 i a hsi)
  set T : Finset (Point n k) := Finset.univ.filter (fun z => InSlice s z ∧ y ≤ z ∧ z ≤ F z)
    with hT
  have hyT : y ∈ T := by simp [hT, hy.1, hyF]
  obtain ⟨z, hz⟩ := Finset.exists_maximal ⟨y, hyT⟩
  have hzT : z ∈ T := hz.1
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
  obtain ⟨hzs, hyz, hzF⟩ := hzT
  have hFT : F z ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sliceMap_in h s z, le_trans hyz hzF, Fmono hzF⟩
  have hFz : F z = z := le_antisymm (hz.2 hFT hzF) hzF
  have hzfix : IsSliceFixed h s z := fixed_of_sliceMap hFz
  obtain ⟨w, _, hw⟩ := hh.2 s
  have e1 := hw z ⟨hzs, hzfix⟩
  have e2 := hw x ⟨hx, hfx⟩
  rw [e2, ← e1]; exact hyz

theorem fixed_le_pre {Q : QASet n k} {h : Point n k → Point n k × Label} (hh : IsSafe h)
    (hhQ : Consistent h Q) {s : Slice n k} {x : Point n k} (hx : InSlice s x)
    (hfx : IsSliceFixed h s x) {y : Point n k} (hy : IsPrefixed Q s y) : x ≤ y := by
  classical
  set F := sliceMap h s with hF
  have Fmono : Monotone F := sliceMap_mono hh.1 s
  have hyF : F y ≤ y := by
    intro i
    simp only [hF, sliceMap]
    cases hsi : s i with
    | none => exact hy.2 h hh.1 hhQ i hsi
    | some a => exact le_of_eq (hy.1 i a hsi).symm
  set T : Finset (Point n k) := Finset.univ.filter (fun z => InSlice s z ∧ z ≤ y ∧ F z ≤ z)
    with hT
  have hyT : y ∈ T := by simp [hT, hy.1, hyF]
  obtain ⟨z, hz⟩ := Finset.exists_minimal ⟨y, hyT⟩
  have hzT : z ∈ T := hz.1
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hzT
  obtain ⟨hzs, hyz, hzF⟩ := hzT
  have hFT : F z ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sliceMap_in h s z, le_trans hzF hyz, Fmono hzF⟩
  have hFz : F z = z := le_antisymm hzF (hz.2 hFT hzF)
  have hzfix : IsSliceFixed h s z := fixed_of_sliceMap hFz
  obtain ⟨w, _, hw⟩ := hh.2 s
  have e1 := hw z ⟨hzs, hzfix⟩
  have e2 := hw x ⟨hx, hfx⟩
  rw [e2, ← e1]; exact hyz

theorem lemma_3 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q)
    (h : Point n k → Point n k × Label) (hh : IsSafe h) (hhQ : Consistent h Q)
    (s : Slice n k) :
    (∀ x : Point n k, InSlice s x → IsSliceFixed h s x → Js Q s ≤ x ∧ x ≤ Ms Q s) ∧
    Js Q s ≤ Ms Q s := by
  have key : ∀ x : Point n k, InSlice s x → IsSliceFixed h s x → Js Q s ≤ x ∧ x ≤ Ms Q s :=
    fun x hx hfx => ⟨Js_le fun y hy => post_le_fixed hh hhQ hx hfx hy,
      le_Ms fun y hy => fixed_le_pre hh hhQ hx hfx hy⟩
  refine ⟨key, ?_⟩
  obtain ⟨x, ⟨hx, hfx⟩, _⟩ := hh.2 s
  exact le_trans (key x hx hfx).1 (key x hx hfx).2

/-- `J(Q) = J_s(Q)` for every slice through `J(Q)` -/
theorem Js_eq_J [NeZero n] (Q : QASet n k) (s : Slice n k) (hs : InSlice s (J Q)) :
    Js Q s = J Q := by
  set a := J Q with ha
  set b := Js Q s with hb
  have hapost : IsPostfixed Q allStar a := post_Js Q allStar
  have hbpost : IsPostfixed Q s b := post_Js Q s
  have hab : a ≤ b := le_Js ⟨hs, fun h hm hc i _ => hapost.2 h hm hc i rfl⟩
  have hbglob : IsPostfixed Q allStar b := by
    refine ⟨fun i c hc => by simp [allStar] at hc, ?_⟩
    intro h hm hc i _
    cases hsi : s i with
    | none => exact hbpost.2 h hm hc i hsi
    | some c =>
      have e1 : b i = c := hbpost.1 i c hsi
      have e2 : a i = c := hs i c hsi
      calc b i = a i := by rw [e1, e2]
        _ ≤ (h a).1 i := hapost.2 h hm hc i rfl
        _ ≤ (h b).1 i := (hm hab).1 i
  exact le_antisymm (le_Js hbglob) hab

theorem Ms_eq_M [NeZero n] (Q : QASet n k) (s : Slice n k) (hs : InSlice s (M Q)) :
    Ms Q s = M Q := by
  set a := M Q with ha
  set b := Ms Q s with hb
  have hapre : IsPrefixed Q allStar a := pre_Ms Q allStar
  have hbpre : IsPrefixed Q s b := pre_Ms Q s
  have hab : b ≤ a := Ms_le ⟨hs, fun h hm hc i _ => hapre.2 h hm hc i rfl⟩
  have hbglob : IsPrefixed Q allStar b := by
    refine ⟨fun i c hc => by simp [allStar] at hc, ?_⟩
    intro h hm hc i _
    cases hsi : s i with
    | none => exact hbpre.2 h hm hc i hsi
    | some c =>
      have e1 : b i = c := hbpre.1 i c hsi
      have e2 : a i = c := hs i c hsi
      calc (h b).1 i ≤ (h a).1 i := (hm hab).1 i
        _ ≤ a i := hapre.2 h hm hc i rfl
        _ = b i := by rw [e1, e2]
  exact le_antisymm hab (Ms_le hbglob)

theorem lemma_5 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) :
    J Q ∈ Fix Q ∧ M Q ∈ Fix Q := by
  obtain ⟨h, hh, hhQ⟩ := hQ
  constructor
  · unfold TarskiQuasiFPT.UpperBound.Fix
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    rw [Js_eq_J Q s hs]
    refine ⟨le_rfl, ?_⟩
    have := (lemma_3 Q ⟨h, hh, hhQ⟩ h hh hhQ s).2
    rwa [Js_eq_J Q s hs] at this
  · unfold TarskiQuasiFPT.UpperBound.Fix
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    rw [Ms_eq_M Q s hs]
    refine ⟨?_, le_rfl⟩
    have := (lemma_3 Q ⟨h, hh, hhQ⟩ h hh hhQ s).2
    rwa [Ms_eq_M Q s hs] at this

theorem lemma_8 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) :
    (FixMinus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsPosSolution g (J Q)) ∧
    (FixPlus Q = ∅ → ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsNegSolution g (M Q)) := by
  classical
  obtain ⟨hJ, hM⟩ := lemma_5 Q hQ
  constructor
  · intro hempty g hg hgQ
    have hnot : J Q ∉ FixMinus Q := by rw [hempty]; simp
    have hex : ∃ y r, Q y = some r ∧ y ≤ J Q ∧ r.2 = Label.pos := by
      by_contra hc
      exact hnot (by unfold FixMinus; simp only [Finset.mem_filter]; exact ⟨hJ, hc⟩)
    obtain ⟨y, r, hy, hyJ, hr⟩ := hex
    refine ⟨fun i => (post_Js Q allStar).2 g hg.1 hgQ i rfl, ?_⟩
    have h1 : (g y).2 ≤ (g (J Q)).2 := (hg.1 hyJ).2
    rw [hgQ y r hy, hr] at h1
    cases h2 : (g (J Q)).2 with
    | pos => rfl
    | neg => rw [h2] at h1; exact absurd h1 (not_le.2 Label.neg_lt_pos)
  · intro hempty g hg hgQ
    have hnot : M Q ∉ FixPlus Q := by rw [hempty]; simp
    have hex : ∃ y r, Q y = some r ∧ M Q ≤ y ∧ r.2 = Label.neg := by
      by_contra hc
      exact hnot (by unfold FixPlus; simp only [Finset.mem_filter]; exact ⟨hM, hc⟩)
    obtain ⟨y, r, hy, hyM, hr⟩ := hex
    refine ⟨fun i => (pre_Ms Q allStar).2 g hg.1 hgQ i rfl, ?_⟩
    have h1 : (g (M Q)).2 ≤ (g y).2 := (hg.1 hyM).2
    rw [hgQ y r hy, hr] at h1
    cases h2 : (g (M Q)).2 with
    | neg => rfl
    | pos => rw [h2] at h1; exact absurd h1 (not_le.2 Label.neg_lt_pos)

theorem post_le_of_fix [NeZero n] {Q : QASet n k} {x : Point n k}
    (hx : x ∈ TarskiQuasiFPT.UpperBound.Fix Q) {s : Slice n k} (hs : InSlice s x)
    {y : Point n k} (hy : IsPostfixed Q s y) : y ≤ x := by
  unfold TarskiQuasiFPT.UpperBound.Fix at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact le_trans (le_Js hy) (hx s hs).1

theorem le_pre_of_fix [NeZero n] {Q : QASet n k} {x : Point n k}
    (hx : x ∈ TarskiQuasiFPT.UpperBound.Fix Q) {s : Slice n k} (hs : InSlice s x)
    {y : Point n k} (hy : IsPrefixed Q s y) : x ≤ y := by
  unfold TarskiQuasiFPT.UpperBound.Fix at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact le_trans (hx s hs).2 (Ms_le hy)

theorem lemma_6 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q)
    (x : Point n k) (i : Fin k)
    (hforce : (∀ h : Point n k → Point n k × Label, Monotone h → Consistent h Q →
                  x i < (h x).1 i) ∨
              (∀ h : Point n k → Point n k × Label, Monotone h → Consistent h Q →
                  (h x).1 i < x i)) :
    x ∉ TarskiQuasiFPT.UpperBound.Fix Q := by
  classical
  intro hx
  obtain ⟨h0, hh0, hh0Q⟩ := hQ
  let s : Slice n k := fun j => if j = i then none else some (x j)
  have hs : InSlice s x := by
    intro j a hj
    by_cases hji : j = i
    · simp [s, hji] at hj
    · simp [s, hji] at hj; exact hj
  have hsi : s i = none := by simp [s]
  rcases hforce with hf | hf
  · have h1 := hf h0 hh0.1 hh0Q
    have hlt : (x i : ℕ) + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt h1) ((h0 x).1 i).isLt
    let v : Point n k := Function.update x i ⟨(x i : ℕ) + 1, hlt⟩
    have hxv : x ≤ v := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [v, Fin.le_def]
      · simp [v, hji]
    have hv : IsPostfixed Q s v := by
      refine ⟨?_, ?_⟩
      · intro j a hj
        by_cases hji : j = i
        · subst hji; simp [hsi] at hj
        · simp [s, hji] at hj; simp [v, hji, hj]
      · intro h hm hc j hj
        by_cases hji : j = i
        · subst hji
          have e : v j = ⟨(x j : ℕ) + 1, hlt⟩ := by simp [v]
          rw [e]
          have := hf h hm hc
          have h2 := (hm hxv).1 j
          rw [Fin.le_def] at h2 ⊢
          rw [Fin.lt_def] at this
          simp only
          omega
        · simp [s, hji] at hj
    have := post_le_of_fix hx hs hv i
    simp [v, Fin.le_def] at this
  · have h1 := hf h0 hh0.1 hh0Q
    have hpos : 0 < (x i : ℕ) := lt_of_le_of_lt (Nat.zero_le _) h1
    have hlt : (x i : ℕ) - 1 < n := lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt
    let v : Point n k := Function.update x i ⟨(x i : ℕ) - 1, hlt⟩
    have hxv : v ≤ x := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [v, Fin.le_def]
      · simp [v, hji]
    have hv : IsPrefixed Q s v := by
      refine ⟨?_, ?_⟩
      · intro j a hj
        by_cases hji : j = i
        · subst hji; simp [hsi] at hj
        · simp [s, hji] at hj; simp [v, hji, hj]
      · intro h hm hc j hj
        by_cases hji : j = i
        · subst hji
          have e : v j = ⟨(x j : ℕ) - 1, hlt⟩ := by simp [v]
          rw [e]
          have := hf h hm hc
          have h2 := (hm hxv).1 j
          rw [Fin.le_def] at h2 ⊢
          rw [Fin.lt_def] at this
          simp only
          omega
        · simp [s, hji] at hj
    have := le_pre_of_fix hx hs hv i
    simp [v, Fin.le_def] at this
    omega

theorem lemma_11 [NeZero n] (Q : QASet n k) (hQ : IsSafeQA Q) (z : Point n k)
    (I : Finset (Fin k)) :
    ((∀ h : Point n k → Point n k × Label, Monotone h → Consistent h Q →
        ∀ i ∈ I, z i ≤ (h z).1 i) →
      ∀ x : Point n k, (∀ j, j ∉ I → z j ≤ x j) → (∃ i ∈ I, x i < z i) →
        x ∉ TarskiQuasiFPT.UpperBound.Fix Q) ∧
    ((∀ h : Point n k → Point n k × Label, Monotone h → Consistent h Q →
        ∀ i ∈ I, (h z).1 i ≤ z i) →
      ∀ x : Point n k, (∀ j, j ∉ I → x j ≤ z j) → (∃ i ∈ I, z i < x i) →
        x ∉ TarskiQuasiFPT.UpperBound.Fix Q) := by
  classical
  constructor
  · intro hz x hxI ⟨i, hiI, hxi⟩ hx
    let s : Slice n k := fun j => if x j < z j then none else some (x j)
    have hs : InSlice s x := by
      intro j a hj
      by_cases hj' : x j < z j
      · simp [s, hj'] at hj
      · simp [s, hj'] at hj; exact hj
    have hw : IsPostfixed Q s (x ⊔ z) := by
      refine ⟨?_, ?_⟩
      · intro j a hj
        by_cases hj' : x j < z j
        · simp [s, hj'] at hj
        · simp [s, hj'] at hj
          rw [← hj]
          simp only [Pi.sup_apply]
          exact sup_eq_left.2 (not_lt.1 hj')
      · intro h hm hc j hj
        have hj' : x j < z j := by
          by_contra hc'; simp [s, hc'] at hj
        have hjI : j ∈ I := by
          by_contra hn; exact absurd (hxI j hn) (not_le.2 hj')
        have e : (x ⊔ z) j = z j := by
          simp only [Pi.sup_apply]; exact sup_eq_right.2 hj'.le
        rw [e]
        exact le_trans (hz h hm hc j hjI) ((hm (show z ≤ x ⊔ z from le_sup_right)).1 j)
    have := post_le_of_fix hx hs hw i
    simp only [Pi.sup_apply] at this
    exact absurd (le_trans le_sup_right this) (not_le.2 hxi)
  · intro hz x hxI ⟨i, hiI, hxi⟩ hx
    let s : Slice n k := fun j => if z j < x j then none else some (x j)
    have hs : InSlice s x := by
      intro j a hj
      by_cases hj' : z j < x j
      · simp [s, hj'] at hj
      · simp [s, hj'] at hj; exact hj
    have hw : IsPrefixed Q s (x ⊓ z) := by
      refine ⟨?_, ?_⟩
      · intro j a hj
        by_cases hj' : z j < x j
        · simp [s, hj'] at hj
        · simp [s, hj'] at hj
          rw [← hj]
          simp only [Pi.inf_apply]
          exact inf_eq_left.2 (not_lt.1 hj')
      · intro h hm hc j hj
        have hj' : z j < x j := by
          by_contra hc'; simp [s, hc'] at hj
        have hjI : j ∈ I := by
          by_contra hn; exact absurd (hxI j hn) (not_le.2 hj')
        have e : (x ⊓ z) j = z j := by
          simp only [Pi.inf_apply]; exact inf_eq_right.2 hj'.le
        rw [e]
        exact le_trans ((hm (show x ⊓ z ≤ z from inf_le_right)).1 j) (hz h hm hc j hjI)
    have := le_pre_of_fix hx hs hw i
    simp only [Pi.inf_apply] at this
    exact absurd (le_trans this inf_le_right) (not_le.2 hxi)

theorem median_exists [NeZero n] {α : Type} (A : Finset α) (φ : α → Fin n) :
    ∃ m : Fin n, A.card ≤ 2 * (A.filter fun p => φ p ≤ m).card ∧
      A.card ≤ 2 * (A.filter fun p => m ≤ φ p).card := by
  classical
  set S : Finset (Fin n) :=
    Finset.univ.filter fun m => A.card ≤ 2 * (A.filter fun p => φ p ≤ m).card with hSdef
  have htop : Finset.univ.max' Finset.univ_nonempty ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (A.filter fun p => φ p ≤ Finset.univ.max' Finset.univ_nonempty) = A :=
      Finset.filter_true_of_mem fun p _ => Finset.le_max' _ _ (Finset.mem_univ _)
    rw [this]; omega
  have hS : S.Nonempty := ⟨_, htop⟩
  set m := S.min' hS with hm
  have hmS : m ∈ S := Finset.min'_mem S hS
  refine ⟨m, by simpa [hSdef] using hmS, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun p => φ p < m)
  have hneg : (A.filter fun p => ¬ φ p < m) = A.filter fun p => m ≤ φ p :=
    Finset.filter_congr fun p _ => not_lt
  rw [hneg] at hsplit
  have hL : 2 * (A.filter fun p => φ p < m).card ≤ A.card := by
    by_cases hne : (A.filter fun p => φ p < m).Nonempty
    · set m' := (A.filter fun p => φ p < m).sup' hne φ with hm'
      have hm'lt : m' < m := by
        rw [hm', Finset.sup'_lt_iff]; intro p hp; exact (Finset.mem_filter.1 hp).2
      have hm'S : m' ∉ S := fun h => absurd (Finset.min'_le S m' h) (not_le.2 hm'lt)
      have hsub : (A.filter fun p => φ p < m) ⊆ A.filter fun p => φ p ≤ m' := by
        intro p hp
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, Finset.le_sup' φ hp⟩
      have h1 := Finset.card_le_card hsub
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm'S
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  omega

theorem halving_step [NeZero n] (c : Fin k) (Rm Rp : Finset (Point n k × Point n k)) :
    ∀ D : Finset (Fin k), c ∉ D → ∃ (A B : Finset (Point n k × Point n k))
      (Jset : Finset (Fin k)) (t : Point n k),
      A ⊆ Rm ∧ B ⊆ Rp ∧ c ∉ Jset ∧
      (∀ p ∈ A, ∀ p' ∈ B, ∀ i ∈ D, (i ∈ Jset → p.1 i ≤ t i ∧ t i ≤ p'.2 i) ∧
        (i ∉ Jset → t i ≤ p.1 i ∧ p'.2 i ≤ t i)) ∧
      Rm.card ≤ 2 ^ D.card * A.card ∧ Rp.card ≤ 2 ^ D.card * B.card := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Rm, Rp, ∅, fun _ => 0, subset_rfl, subset_rfl, by simp, by simp, by simp, by simp⟩
  | insert i D hiD ih =>
    intro hc
    have hci : c ≠ i := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨A, B, Jset, t, hA, hB, hJ, hsep, hcA, hcB⟩ :=
      ih (fun h => hc (Finset.mem_insert_of_mem h))
    obtain ⟨a, ha1, ha2⟩ := median_exists A (fun p => p.1 i)
    obtain ⟨b, hb1, hb2⟩ := median_exists B (fun p => p.2 i)
    rw [Finset.card_insert_of_notMem hiD, pow_succ]
    by_cases hab : a ≤ b
    · refine ⟨A.filter (fun p => p.1 i ≤ a), B.filter (fun p => b ≤ p.2 i), insert i Jset,
        Function.update t i a, (Finset.filter_subset _ _).trans hA,
        (Finset.filter_subset _ _).trans hB, ?_, ?_, ?_, ?_⟩
      · simp [hJ, hci]
      · intro p hp p' hp' j hj
        rw [Finset.mem_filter] at hp hp'
        by_cases hji : j = i
        · rw [hji]
          simp only [Function.update_self, Finset.mem_insert_self, not_true_eq_false,
            IsEmpty.forall_iff, and_true, forall_const]
          exact ⟨hp.2, le_trans hab hp'.2⟩
        · have hjD : j ∈ D := by
            rcases Finset.mem_insert.1 hj with h | h
            · exact absurd h hji
            · exact h
          have := hsep p hp.1 p' hp'.1 j hjD
          simpa [Function.update_of_ne hji, Finset.mem_insert, hji] using this
      · calc Rm.card ≤ 2 ^ D.card * A.card := hcA
          _ ≤ 2 ^ D.card * (2 * (A.filter fun p => p.1 i ≤ a).card) :=
            Nat.mul_le_mul_left _ ha1
          _ = _ := by ring
      · calc Rp.card ≤ 2 ^ D.card * B.card := hcB
          _ ≤ 2 ^ D.card * (2 * (B.filter fun p => b ≤ p.2 i).card) :=
            Nat.mul_le_mul_left _ hb2
          _ = _ := by ring
    · have hba : b < a := lt_of_not_ge hab
      refine ⟨A.filter (fun p => a ≤ p.1 i), B.filter (fun p => p.2 i ≤ b), Jset.erase i,
        Function.update t i b, (Finset.filter_subset _ _).trans hA,
        (Finset.filter_subset _ _).trans hB, ?_, ?_, ?_, ?_⟩
      · simp [hJ]
      · intro p hp p' hp' j hj
        rw [Finset.mem_filter] at hp hp'
        by_cases hji : j = i
        · rw [hji]
          simp only [Function.update_self, Finset.mem_erase, ne_eq, not_true_eq_false,
            false_and, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
          exact ⟨le_trans hba.le hp.2, hp'.2⟩
        · have hjD : j ∈ D := by
            rcases Finset.mem_insert.1 hj with h | h
            · exact absurd h hji
            · exact h
          have := hsep p hp.1 p' hp'.1 j hjD
          simpa [Function.update_of_ne hji, Finset.mem_erase, hji] using this
      · calc Rm.card ≤ 2 ^ D.card * A.card := hcA
          _ ≤ 2 ^ D.card * (2 * (A.filter fun p => a ≤ p.1 i).card) :=
            Nat.mul_le_mul_left _ ha2
          _ = _ := by ring
      · calc Rp.card ≤ 2 ^ D.card * B.card := hcB
          _ ≤ 2 ^ D.card * (2 * (B.filter fun p => p.2 i ≤ b).card) :=
            Nat.mul_le_mul_left _ hb1
          _ = _ := by ring

theorem lemma_10 [NeZero n] (c : Fin k) (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q) (hR : (badPairs Q c).Nonempty) :
    ∃ Sm Sp : Finset (Point n k), Sm ⊆ FixMinus Q ∧ Sp ⊆ FixPlus Q ∧
      (badPairs Q c).card ≤ 2 ^ k * ((badPairs Q c).filter fun p => p.1 ∈ Sm).card ∧
      (badPairs Q c).card ≤ 2 ^ k * ((badPairs Q c).filter fun p => p.2 ∈ Sp).card ∧
      IsAntipodal c Sm Sp := by
  classical
  have hmemR : ∀ p ∈ badPairs Q c, p.1 ∈ FixMinus Q ∧ p.2 ∈ FixPlus Q ∧ p.2 c < p.1 c := by
    intro p hp
    simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  obtain ⟨q, hq1, hq2⟩ := median_exists (badPairs Q c) (fun p => p.2 c)
  obtain ⟨A, B, Jset, t, hA, hB, hJ, hsep, hcA, hcB⟩ :=
    halving_step c ((badPairs Q c).filter fun p => q ≤ p.2 c)
      ((badPairs Q c).filter fun p => p.2 c ≤ q) (Finset.univ.erase c) (by simp)
  have hcard : (Finset.univ.erase c).card = (c : ℕ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard] at hcA hcB
  have hk : (2 : ℕ) ^ k = 2 * 2 ^ (c : ℕ) := by
    calc (2 : ℕ) ^ k = 2 ^ ((c : ℕ) + 1) := by rw [hc]
      _ = 2 * 2 ^ (c : ℕ) := by rw [pow_succ]; ring
  refine ⟨A.image Prod.fst, B.image Prod.snd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (hmemR p (Finset.mem_filter.1 (hA hp)).1).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (hmemR p (Finset.mem_filter.1 (hB hp)).1).2.1
  · have hsub : A ⊆ (badPairs Q c).filter fun p => p.1 ∈ A.image Prod.fst := by
      intro p hp
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hA hp)).1, Finset.mem_image_of_mem _ hp⟩
    have h1 := Finset.card_le_card hsub
    calc (badPairs Q c).card ≤ 2 * ((badPairs Q c).filter fun p => q ≤ p.2 c).card := hq2
      _ ≤ 2 * (2 ^ (c : ℕ) * A.card) := Nat.mul_le_mul_left _ hcA
      _ = 2 ^ k * A.card := by rw [hk]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  · have hsub : B ⊆ (badPairs Q c).filter fun p => p.2 ∈ B.image Prod.snd := by
      intro p hp
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hB hp)).1, Finset.mem_image_of_mem _ hp⟩
    have h1 := Finset.card_le_card hsub
    calc (badPairs Q c).card ≤ 2 * ((badPairs Q c).filter fun p => p.2 c ≤ q).card := hq1
      _ ≤ 2 * (2 ^ (c : ℕ) * B.card) := Nat.mul_le_mul_left _ hcB
      _ = 2 ^ k * B.card := by rw [hk]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  · refine ⟨Jset, Function.update t c q, hJ, ?_, ?_⟩
    · intro x hx y hy i
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hy
      have hpm := Finset.mem_filter.1 (hA hp)
      have hpp := Finset.mem_filter.1 (hB hp')
      by_cases hic : i = c
      · rw [hic]
        simp only [Function.update_self]
        exact ⟨fun h => absurd h hJ, fun _ => ⟨le_trans hpm.2 (hmemR p hpm.1).2.2.le, hpp.2⟩⟩
      · rw [Function.update_of_ne hic]
        exact hsep p hp p' hp' i (by simp [hic])
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have hpm := Finset.mem_filter.1 (hA hp)
      simp only [Function.update_self]
      exact lt_of_le_of_lt hpm.2 (hmemR p hpm.1).2.2

end TQC

theorem solution {n k : ℕ} [NeZero n] (c : Fin k) (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q) (hR : (badPairs Q c).Nonempty) :
    ∃ Sm Sp : Finset (Point n k), Sm ⊆ FixMinus Q ∧ Sp ⊆ FixPlus Q ∧
      (badPairs Q c).card ≤ 2 ^ k * ((badPairs Q c).filter fun p => p.1 ∈ Sm).card ∧
      (badPairs Q c).card ≤ 2 ^ k * ((badPairs Q c).filter fun p => p.2 ∈ Sp).card ∧
      IsAntipodal c Sm Sp := by
  exact TQC.lemma_10 c hc Q hQ hR
