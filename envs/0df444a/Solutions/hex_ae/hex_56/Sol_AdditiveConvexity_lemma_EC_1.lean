-- Prove2me | solution 1 for AdditiveConvexity.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:00:23.380905+00:00
-- url     : https://prove2.me/submissions/1d5c2e94-e218-4b50-9ca5-a0f054ff1a2f

import Mathlib
import Definitions.hex_91.hex_b2.Def_AdditiveConvexity_IsKarushDecomposition

open Set AdditiveConvexity

/-- Weighted three-point convexity: `f z (w - x) ≤ (w - z) f x + (z - x) f w` for `x ≤ z ≤ w`. -/
lemma ec1_three {A : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ A f) {x z w : ℝ} (hx : x ∈ A)
    (hw : w ∈ A) (hxz : x ≤ z) (hzw : z ≤ w) (hxw : x < w) :
    f z * (w - x) ≤ (w - z) * f x + (z - x) * f w := by
  have hd : 0 < w - x := sub_pos.2 hxw
  have ha : 0 ≤ (w - z) / (w - x) := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ (z - x) / (w - x) := div_nonneg (by linarith) hd.le
  have hab : (w - z) / (w - x) + (z - x) / (w - x) = 1 := by field_simp; ring
  have key := hf.2 hx hw ha hb hab
  simp only [smul_eq_mul] at key
  have hz : (w - z) / (w - x) * x + (z - x) / (w - x) * w = z := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  rw [hz] at key
  have := mul_le_mul_of_nonneg_right key hd.le
  calc f z * (w - x) ≤ ((w - z) / (w - x) * f x + (z - x) / (w - x) * f w) * (w - x) := this
    _ = (w - z) * f x + (z - x) * f w := by field_simp

lemma ec1_mono_right {A : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ A φ) {S : ℝ} (hS : S ∈ A)
    (hmin : ∀ a ∈ A, φ S ≤ φ a) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hSx : S ≤ x)
    (hxy : x ≤ y) : φ x ≤ φ y := by
  rcases hSx.eq_or_lt with h | h
  · subst h; exact hmin y hy
  · exact hφ.le_right_of_left_le'' hS hy h hxy (hmin x hx)

lemma ec1_anti_left {A : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ A φ) {S : ℝ} (hS : S ∈ A)
    (hmin : ∀ a ∈ A, φ S ≤ φ a) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y)
    (hyS : y ≤ S) : φ y ≤ φ x := by
  rcases hyS.eq_or_lt with h | h
  · subst h; exact hmin x hx
  · exact hφ.le_left_of_right_le'' hx hS hxy h (hmin y hy)

lemma ec1_part2 {A B : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hφ : ConvexOn ℝ A φ) {S : ℝ} (hS : S ∈ A)
    (hmin : ∀ a ∈ A, φ S ≤ φ a) :
    IsKarushDecomposition A B φ (fun a => φ (max S a) - φ S) (fun b => φ (min S b)) ∧
      ∀ a ∈ A, ∀ b ∈ B, a ≤ b →
        IsLeast (φ '' (A ∩ Set.Icc a b)) (φ (max S a) - φ S + φ (min S b)) := by
  have hAo : A.OrdConnected := hA.ordConnected
  have hmax : ∀ a ∈ A, max S a ∈ A := fun a ha => by
    rcases le_total S a with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hminB : ∀ b ∈ B, min S b ∈ A := fun b hb => by
    rcases le_total S b with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      obtain ⟨a, ha, hab⟩ := hBA b hb
      exact hAo.out ha hS ⟨hab, h⟩
  have hIsLeast : ∀ a ∈ A, ∀ b ∈ B, a ≤ b →
      IsLeast (φ '' (A ∩ Set.Icc a b)) (φ (max S a) - φ S + φ (min S b)) := by
    intro a ha b hb hab
    rcases le_or_gt S a with h1 | h1
    · have hb' : S ≤ b := h1.trans hab
      rw [max_eq_right h1, min_eq_left hb']
      refine ⟨⟨a, ⟨ha, le_rfl, hab⟩, by ring⟩, ?_⟩
      rintro _ ⟨x, ⟨hx, hax, hxb⟩, rfl⟩
      have := ec1_mono_right hφ hS hmin ha hx h1 hax
      linarith
    rcases le_or_gt b S with h2 | h2
    · have hbA : b ∈ A := hAo.out ha hS ⟨hab, h2⟩
      rw [max_eq_left h1.le, min_eq_right h2]
      refine ⟨⟨b, ⟨hbA, hab, le_rfl⟩, by ring⟩, ?_⟩
      rintro _ ⟨x, ⟨hx, hax, hxb⟩, rfl⟩
      have := ec1_anti_left hφ hS hmin hx hbA hxb h2
      linarith
    · rw [max_eq_left h1.le, min_eq_left h2.le]
      refine ⟨⟨S, ⟨hS, h1.le, h2.le⟩, by ring⟩, ?_⟩
      rintro _ ⟨x, ⟨hx, -, -⟩, rfl⟩
      have := hmin x hx
      linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hIsLeast⟩
  · refine ⟨hA, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hw : a * max S x + b * max S y ∈ A := by
      have := hA (hmax x hx) (hmax y hy) ha hb hab
      simpa [smul_eq_mul] using this
    have h1 : max S (a * x + b * y) ≤ a * max S x + b * max S y := by
      apply max_le
      · have := mul_le_mul_of_nonneg_left (le_max_left S x) ha
        have := mul_le_mul_of_nonneg_left (le_max_left S y) hb
        have : S = a * S + b * S := by rw [← add_mul, hab, one_mul]
        linarith
      · nlinarith [le_max_right S x, le_max_right S y]
    have hz : max S (a * x + b * y) ∈ A := hmax _ (by
      have := hA hx hy ha hb hab
      simpa [smul_eq_mul] using this)
    have h2 := ec1_mono_right hφ hS hmin hz hw (le_max_left _ _) h1
    have h3 := hφ.2 (hmax x hx) (hmax y hy) ha hb hab
    simp only [smul_eq_mul] at h3
    have : a * φ S + b * φ S = φ S := by rw [← add_mul, hab, one_mul]
    linarith
  · intro x hx y hy hxy
    simp only
    have := ec1_mono_right hφ hS hmin (hmax x hx) (hmax y hy) (le_max_left _ _)
      (max_le_max le_rfl hxy)
    linarith
  · refine ⟨hB, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hw : a * min S x + b * min S y ∈ A := by
      have := hA (hminB x hx) (hminB y hy) ha hb hab
      simpa [smul_eq_mul] using this
    have h1 : a * min S x + b * min S y ≤ min S (a * x + b * y) := by
      apply le_min
      · have := mul_le_mul_of_nonneg_left (min_le_left S x) ha
        have := mul_le_mul_of_nonneg_left (min_le_left S y) hb
        have : S = a * S + b * S := by rw [← add_mul, hab, one_mul]
        linarith
      · nlinarith [min_le_right S x, min_le_right S y]
    have hz : min S (a * x + b * y) ∈ A := hminB _ (by
      have := hB hx hy ha hb hab
      simpa [smul_eq_mul] using this)
    have h2 := ec1_anti_left hφ hS hmin hw hz h1 (min_le_left _ _)
    have h3 := hφ.2 (hminB x hx) (hminB y hy) ha hb hab
    simp only [smul_eq_mul] at h3
    linarith
  · intro x hx y hy hxy
    exact ec1_anti_left hφ hS hmin (hminB x hx) (hminB y hy) (min_le_min le_rfl hxy)
      (min_le_left _ _)
  · intro a ha b hb hab v hv
    exact hv.unique (hIsLeast a ha b hb hab)

/-- A minimizer over `A ∩ [ℓ, r]` lying strictly inside `(ℓ, r)` minimizes over all of `A`. -/
lemma ec1_local_global {A : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hφ : ConvexOn ℝ A φ)
    {ℓ r c : ℝ} (hc : c ∈ A) (hℓc : ℓ < c) (hcr : c < r)
    (hmin : ∀ t ∈ A, t ∈ Icc ℓ r → φ c ≤ φ t) : ∀ x ∈ A, φ c ≤ φ x := by
  have hAo : A.OrdConnected := hA.ordConnected
  intro x hx
  by_cases hxr : x ≤ r
  · by_cases hxl : ℓ ≤ x
    · exact hmin x hx ⟨hxl, hxr⟩
    · push_neg at hxl
      have hℓ : ℓ ∈ A := hAo.out hx hc ⟨hxl.le, hℓc.le⟩
      have := hφ.le_left_of_right_le'' hx hc hxl.le hℓc (hmin ℓ hℓ ⟨le_rfl, hℓc.le.trans hcr.le⟩)
      linarith [hmin ℓ hℓ ⟨le_rfl, hℓc.le.trans hcr.le⟩]
  · push_neg at hxr
    have hr : r ∈ A := hAo.out hc hx ⟨hcr.le, hxr.le⟩
    have h1 := hmin r hr ⟨hℓc.le.trans hcr.le, le_rfl⟩
    have := hφ.le_right_of_left_le'' hc hx hcr hxr.le h1
    linarith

/-- Without a minimizer, `φ` is monotone or antitone on the interior of `A`. -/
lemma ec1_mono_or_anti {A : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hφ : ConvexOn ℝ A φ)
    (hno : ¬ ∃ S ∈ A, ∀ a ∈ A, φ S ≤ φ a) :
    MonotoneOn φ (interior A) ∨ AntitoneOn φ (interior A) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnm, hna⟩ := hcon
  simp only [MonotoneOn, AntitoneOn, not_forall, not_le, exists_prop] at hnm hna
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := hnm
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ := hna
  have hIo : (interior A).OrdConnected := hA.interior.ordConnected
  set ℓ := min x p
  set r := max y q
  have hℓ : ℓ ∈ interior A := by
    show min x p ∈ interior A
    rcases min_choice x p with h | h <;> rw [h] <;> assumption
  have hr : r ∈ interior A := by
    show max y q ∈ interior A
    rcases max_choice y q with h | h <;> rw [h] <;> assumption
  have hK : Icc ℓ r ⊆ interior A := hIo.out hℓ hr
  have hℓr : ℓ ≤ r := (min_le_left x p).trans (hxy.trans (le_max_left y q))
  obtain ⟨c, hcK, hcmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hℓr)
    ((hφ.continuousOn_interior).mono hK)
  have hsub : interior A ⊆ A := interior_subset
  have hmin : ∀ t ∈ Icc ℓ r, φ c ≤ φ t := fun t ht => hcmin ht
  have hxK : x ∈ Icc ℓ r := ⟨min_le_left _ _, hxy.trans (le_max_left _ _)⟩
  have hyK : y ∈ Icc ℓ r := ⟨(min_le_left _ _).trans hxy, le_max_left _ _⟩
  have hpK : p ∈ Icc ℓ r := ⟨min_le_right _ _, hpq.trans (le_max_right _ _)⟩
  have hqK : q ∈ Icc ℓ r := ⟨(min_le_right _ _).trans hpq, le_max_right _ _⟩
  rcases hcK.1.eq_or_lt with hcl | hcl
  · -- c = ℓ ≤ x ≤ y: then φ x ≤ φ y
    rw [← hcl] at hmin
    rcases (min_le_left x p : ℓ ≤ x).eq_or_lt with h | h
    · have : φ x ≤ φ y := by have := hmin y hyK; simp only [ℓ] at this; rwa [h] at this
      linarith
    · have := hφ.le_right_of_left_le'' (hsub hℓ) (hsub hy) h hxy (hmin x hxK)
      linarith
  rcases hcK.2.eq_or_lt with hcr | hcr
  · rw [hcr] at hmin
    rcases (le_max_right y q : q ≤ r).eq_or_lt with h | h
    · have : φ q ≤ φ p := by rw [h]; exact hmin p hpK
      linarith
    · have := hφ.le_left_of_right_le'' (hsub hp) (hsub hr) hpq h (hmin q hqK)
      linarith
  · apply hno
    refine ⟨c, hsub (hK hcK), ec1_local_global hA hφ (hsub (hK hcK)) hcl hcr ?_⟩
    intro t _ ht
    exact hmin t ht

lemma ec1_mem_interior {A : Set ℝ} (hA : Convex ℝ A) {s t u : ℝ} (hs : s ∈ A) (hu : u ∈ A)
    (h1 : s < t) (h2 : t < u) : t ∈ interior A :=
  (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans (hA.ordConnected.out hs hu)))
    ⟨h1, h2⟩

lemma ec1_mono_ext {A : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hφ : ConvexOn ℝ A φ)
    (hm : MonotoneOn φ (interior A)) : MonotoneOn φ {t | t ∈ A ∧ ∃ s ∈ A, s < t} := by
  rintro x ⟨hx, s, hs, hsx⟩ y ⟨hy, -⟩ hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  have hxi := ec1_mem_interior hA hs hy hsx h
  have hzi := ec1_mem_interior hA hs hy (show s < (x + y) / 2 by linarith)
    (show (x + y) / 2 < y by linarith)
  have h1 := hm hxi hzi (show x ≤ (x + y) / 2 by linarith)
  have := hφ.le_right_of_left_le'' hx hy (show x < (x + y) / 2 by linarith)
    (show (x + y) / 2 ≤ y by linarith) h1
  linarith

lemma ec1_anti_ext {A : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hφ : ConvexOn ℝ A φ)
    (hm : AntitoneOn φ (interior A)) : AntitoneOn φ {t | t ∈ A ∧ ∃ u ∈ A, t < u} := by
  rintro x ⟨hx, -⟩ y ⟨hy, u, hu, hyu⟩ hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  have hyi := ec1_mem_interior hA hx hu h hyu
  have hzi := ec1_mem_interior hA hx hu (show x < (x + y) / 2 by linarith)
    (show (x + y) / 2 < u by linarith)
  have h1 := hm hzi hyi (show (x + y) / 2 ≤ y by linarith)
  have := hφ.le_left_of_right_le'' hx hy (show x ≤ (x + y) / 2 by linarith)
    (show (x + y) / 2 < y by linarith) h1
  linarith

lemma ec1_comb {a b x y α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : α ≤ x)
    (hy : α ≤ y) (h : a * x + b * y = α) : (α < x → a = 0) ∧ (α < y → b = 0) := by
  have e : a * (x - α) + b * (y - α) = 0 := by linear_combination h - α * hab
  have h1 := mul_nonneg ha (sub_nonneg.2 hx)
  have h2 := mul_nonneg hb (sub_nonneg.2 hy)
  constructor
  · intro hlt; by_contra hne
    have := mul_pos (lt_of_le_of_ne ha (Ne.symm hne)) (sub_pos.2 hlt); linarith
  · intro hlt; by_contra hne
    have := mul_pos (lt_of_le_of_ne hb (Ne.symm hne)) (sub_pos.2 hlt); linarith

/-- No minimizer and `φ` monotone off the left end of `A`. -/
lemma ec1_caseM {A B : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hφ : ConvexOn ℝ A φ)
    (hno : ¬ ∃ S ∈ A, ∀ a ∈ A, φ S ≤ φ a)
    (hmono : MonotoneOn φ {t | t ∈ A ∧ ∃ s ∈ A, s < t}) :
    ∃ G H : ℝ → ℝ, IsKarushDecomposition A B φ G H := by
  classical
  have hAo : A.OrdConnected := hA.ordConnected
  have hnoS : ∀ S ∈ A, ∃ x ∈ A, φ x < φ S := by
    intro S hS; by_contra h; push_neg at h; exact hno ⟨S, hS, h⟩
  by_cases hα : ∃ α ∈ A, ∀ t ∈ A, α ≤ t
  swap
  · -- no left end: `G = φ`, `H = 0`
    push_neg at hα
    refine ⟨φ, 0, hφ, fun x hx y hy hxy => ?_, convexOn_const 0 hB,
      fun _ _ _ _ _ => le_rfl, ?_⟩
    · obtain ⟨s, hs, hsx⟩ := hα x hx
      exact hmono ⟨hx, s, hs, hsx⟩ ⟨hy, s, hs, hsx.trans_le hxy⟩ hxy
    · rintro a ha b hb hab v ⟨⟨c, ⟨hc, hac, hcb⟩, rfl⟩, hlow⟩
      obtain ⟨s, hs, hsa⟩ := hα a ha
      have h1 : φ c ≤ φ a := hlow ⟨a, ⟨ha, le_rfl, hab⟩, rfl⟩
      have h2 := hmono ⟨ha, s, hs, hsa⟩ ⟨hc, s, hs, hsa.trans_le hac⟩ hac
      simp only [Pi.zero_apply, add_zero]
      linarith
  obtain ⟨α, hαA, hαle⟩ := hα
  set I' := {t | t ∈ A ∧ ∃ s ∈ A, s < t} with hI'def
  have hI' : ∀ t ∈ A, α < t → t ∈ I' := fun t ht h => ⟨ht, α, hαA, h⟩
  have hBα : ∀ b ∈ B, α ≤ b := fun b hb => by
    obtain ⟨a, ha, hab⟩ := hBA b hb; exact (hαle a ha).trans hab
  obtain ⟨x0, hx0, hfx0⟩ := hnoS α hαA
  have hαx0 : α < x0 := lt_of_le_of_ne (hαle x0 hx0) (by rintro rfl; exact lt_irrefl _ hfx0)
  have hbdd : BddBelow (φ '' I') := by
    obtain ⟨p1, hp1def⟩ : ∃ p : ℝ, p = (α + x0) / 2 := ⟨_, rfl⟩
    have hp1 : p1 ∈ A := hAo.out hαA hx0 ⟨by linarith, by linarith⟩
    have hp1I : p1 ∈ I' := hI' p1 hp1 (by linarith)
    have hx0I : x0 ∈ I' := hI' x0 hx0 hαx0
    set σ := (φ x0 - φ p1) / (x0 - p1)
    have hσ : 0 ≤ σ := div_nonneg (by linarith [hmono hp1I hx0I (by linarith)]) (by linarith)
    refine ⟨φ p1 - (p1 - α) * σ, ?_⟩
    rintro _ ⟨t, ⟨ht, s, hs, hst⟩, rfl⟩
    have hαt := hαle t ht
    rcases le_or_gt p1 t with h | h
    · have := hmono hp1I ⟨ht, s, hs, hst⟩ h
      nlinarith
    · have hsl := hφ.slope_mono_adjacent ht hx0 h (by linarith)
      rw [div_le_iff₀ (by linarith)] at hsl
      nlinarith
  have hLle : ∀ t ∈ A, α < t → sInf (φ '' I') ≤ φ t := fun t ht h =>
    csInf_le hbdd ⟨t, hI' t ht h, rfl⟩
  set L := sInf (φ '' I') with hLdef
  have hLα : L < φ α := (hLle x0 hx0 hαx0).trans_lt hfx0
  have hε : ∀ ε > 0, ∀ z ∈ A, α < z → ∃ w ∈ A, α < w ∧ w ≤ z ∧ φ w < L + ε := by
    intro ε hε z hz hαz
    obtain ⟨_, ⟨w0, ⟨hw0, s, hs, hsw0⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (⟨φ z, z, hI' z hz hαz, rfl⟩ : (φ '' I').Nonempty) (show L < L + ε by linarith)
    have hαw0 : α < w0 := lt_of_le_of_lt (hαle s hs) hsw0
    rcases le_or_gt w0 z with h | h
    · exact ⟨w0, hw0, hαw0, h, hlt⟩
    · exact ⟨z, hz, hαz, le_rfl,
        lt_of_le_of_lt (hmono (hI' z hz hαz) (hI' w0 hw0 hαw0) h.le) hlt⟩
  -- convexity across the left end
  have hmix : ∀ y ∈ A, α < y → ∀ a b : ℝ, 0 ≤ a → 0 < b → a + b = 1 →
      φ (a * α + b * y) ≤ a * L + b * φ y := by
    intro y hy hαy a b ha hb hab
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simp
    have ha' : a = 1 - b := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = a * α + b * y := ⟨_, rfl⟩
    rw [← hz]
    have e1 : z - α = b * (y - α) := by rw [hz, ha']; ring
    have e2 : y - z = a * (y - α) := by rw [hz, ha']; ring
    have hαz : α < z := by nlinarith [mul_pos hb (sub_pos.2 hαy)]
    have hzy : z < y := by nlinarith [mul_pos ha0 (sub_pos.2 hαy)]
    have hzA : z ∈ A := hAo.out hαA hy ⟨hαz.le, hzy.le⟩
    refine le_of_forall_pos_lt_add fun ε hεpos => ?_
    obtain ⟨w, hw, hαw, hwz, hfw⟩ := hε ε hεpos z hzA hαz
    have hwy : w < y := hwz.trans_lt hzy
    have h3 := ec1_three hφ hw hy hwz hzy.le hwy
    have hmon := hmono (hI' w hw hαw) (hI' y hy hαy) hwy.le
    have e3 : (a * φ w + b * φ y) * (y - w) - ((y - z) * φ w + (z - w) * φ y)
        = a * (w - α) * (φ y - φ w) := by rw [hz, ha']; ring
    have hkey : φ z * (y - w) ≤ (a * φ w + b * φ y) * (y - w) := by
      nlinarith [mul_nonneg (mul_nonneg ha0.le (show 0 ≤ w - α by linarith))
        (show 0 ≤ φ y - φ w by linarith)]
    have hfz : φ z ≤ a * φ w + b * φ y := le_of_mul_le_mul_right hkey (by linarith)
    have : a * φ w ≤ a * (L + ε) := mul_le_mul_of_nonneg_left hfw.le ha0.le
    have : a ≤ 1 := by linarith
    nlinarith
  have hBz : ∀ x ∈ B, x ≠ α → α < x := fun x hx h => lt_of_le_of_ne (hBα x hx) (Ne.symm h)
  have hAz : ∀ x ∈ A, x ≠ α → α < x := fun x hx h => lt_of_le_of_ne (hαle x hx) (Ne.symm h)
  refine ⟨fun a => if a = α then L else φ a, fun b => if b = α then φ b - L else 0,
    ⟨hA, ?_⟩, ?_, ⟨hB, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have hzA : a * x + b * y ∈ A := by simpa [smul_eq_mul] using hA hx hy ha hb hab
    by_cases hxα : x = α <;> by_cases hyα : y = α
    · subst x; subst y
      have : a * α + b * α = α := by rw [← add_mul, hab, one_mul]
      rw [this, if_pos rfl, ← add_mul, hab, one_mul]
    · subst x
      rw [if_pos rfl, if_neg hyα]
      rcases hb.eq_or_lt with hb0 | hb0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have hz : a * α + b * y ≠ α := by
          intro h; have := hAz y hy hyα
          exact hb0.ne' ((ec1_comb ha hb hab le_rfl this.le h).2 this)
        rw [if_neg hz]
        exact hmix y hy (hAz y hy hyα) a b ha hb0 hab
    · subst y
      rw [if_pos rfl, if_neg hxα]
      rcases ha.eq_or_lt with ha0 | ha0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1; simp
      · have hz : a * x + b * α ≠ α := by
          intro h; have := hAz x hx hxα
          exact ha0.ne' ((ec1_comb ha hb hab this.le le_rfl h).1 this)
        rw [if_neg hz]
        have := hmix x hx (hAz x hx hxα) b a hb ha0 (by linarith)
        rw [add_comm (a * x)]; linarith
    · have h1 := hAz x hx hxα
      have h2 := hAz y hy hyα
      have hz : a * x + b * y ≠ α := by
        intro h
        have c := ec1_comb ha hb hab h1.le h2.le h
        linarith [c.1 h1, c.2 h2]
      rw [if_neg hz, if_neg hxα, if_neg hyα]
      simpa [smul_eq_mul] using hφ.2 hx hy ha hb hab
  · intro x hx y hy hxy
    simp only
    by_cases hxα : x = α
    · by_cases hyα : y = α
      · rw [hxα, hyα]
      · rw [if_pos hxα, if_neg hyα]; exact hLle y hy (hAz y hy hyα)
    · have h1 := hAz x hx hxα
      have hyα : y ≠ α := by intro h; linarith
      rw [if_neg hxα, if_neg hyα]
      exact hmono (hI' x hx h1) (hI' y hy (hAz y hy hyα)) hxy
  · have hH0 : ∀ x ∈ B, 0 ≤ (if x = α then φ x - L else 0) := by
      intro x hx; split_ifs with h
      · rw [h]; linarith
      · exact le_rfl
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have hzB : a * x + b * y ∈ B := by simpa [smul_eq_mul] using hB hx hy ha hb hab
    by_cases hz : a * x + b * y = α
    · by_cases hxα : x = α
      · by_cases hyα : y = α
        · subst x; subst y
          rw [if_pos hz, if_pos rfl, hz]
          nlinarith
        · have := hBz y hy hyα
          subst x
          have hb0 : b = 0 := (ec1_comb ha hb hab le_rfl this.le hz).2 this
          have ha1 : a = 1 := by linarith
          subst hb0; subst ha1; simp
      · have := hBz x hx hxα
        have h' := hBα y hy
        have ha0 : a = 0 := (ec1_comb ha hb hab this.le h' hz).1 this
        have hb1 : b = 1 := by linarith
        subst ha0; subst hb1; simp
    · rw [if_neg hz]
      have := hH0 x hx
      have := hH0 y hy
      positivity
  · intro x hx y hy hxy
    simp only
    by_cases hyα : y = α
    · have : x = α := le_antisymm (hyα ▸ hxy) (hBα x hx)
      rw [this, hyα]
    · rw [if_neg hyα]; split_ifs with h
      · rw [h]; linarith
      · exact le_rfl
  · rintro a ha b hb hab v ⟨⟨c, ⟨hc, hac, hcb⟩, rfl⟩, hlow⟩
    have hlow' : ∀ x ∈ A, a ≤ x → x ≤ b → φ c ≤ φ x := fun x hx h1 h2 =>
      hlow ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    by_cases haα : a = α
    · by_cases hbα : b = α
      · subst a
        have hca : c = α := le_antisymm (hbα ▸ hcb) hac
        dsimp only
        rw [if_pos rfl, if_pos hbα, hca, hbα]; ring
      · exfalso
        have hαb := hBz b hb hbα
        apply hno
        refine ⟨c, hc, fun x hx => ?_⟩
        rcases le_or_gt x b with hxb | hxb
        · exact hlow' x hx (haα ▸ hαle x hx) hxb
        · have hbA : b ∈ A := hAo.out hαA hx ⟨hαb.le, hxb.le⟩
          have h1 := hlow' b hbA hab le_rfl
          have h2 := hmono (hI' b hbA hαb) (hI' x hx (hαb.trans hxb)) hxb.le
          linarith
    · have h1 := hAz a ha haα
      have hbα : b ≠ α := by intro h; linarith
      dsimp only
      rw [if_neg haα, if_neg hbα, add_zero]
      have := hlow' a ha le_rfl hab
      have := hmono (hI' a ha h1) (hI' c hc (h1.trans_le hac)) hac
      linarith

/-- No minimizer and `φ` antitone off the right end of `A`. -/
lemma ec1_caseN {A B : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hφ : ConvexOn ℝ A φ)
    (hno : ¬ ∃ S ∈ A, ∀ a ∈ A, φ S ≤ φ a)
    (hanti : AntitoneOn φ {t | t ∈ A ∧ ∃ u ∈ A, t < u}) :
    ∃ G H : ℝ → ℝ, IsKarushDecomposition A B φ G H := by
  classical
  have hAo : A.OrdConnected := hA.ordConnected
  have hnoS : ∀ S ∈ A, ∃ x ∈ A, φ x < φ S := by
    intro S hS; by_contra h; push_neg at h; exact hno ⟨S, hS, h⟩
  set I'' := {t | t ∈ A ∧ ∃ u ∈ A, t < u} with hI''def
  have hinA : ∀ b ∈ B, (∃ u ∈ A, b < u) → b ∈ A := by
    rintro b hb ⟨u, hu, hbu⟩
    obtain ⟨a, ha, hab⟩ := hBA b hb
    exact hAo.out ha hu ⟨hab, hbu.le⟩
  by_cases htop : ∃ b0 ∈ B, ∀ u ∈ A, u ≤ b0
  swap
  · push_neg at htop
    have hBI : ∀ b ∈ B, b ∈ I'' := fun b hb => ⟨hinA b hb (htop b hb), htop b hb⟩
    refine ⟨0, φ, convexOn_const 0 hA, fun _ _ _ _ _ => le_rfl,
      hφ.subset (fun b hb => (hBI b hb).1) hB,
      fun x hx y hy hxy => hanti (hBI x hx) (hBI y hy) hxy, ?_⟩
    rintro a ha b hb hab v ⟨⟨c, ⟨hc, hac, hcb⟩, rfl⟩, hlow⟩
    have hbI := hBI b hb
    obtain ⟨u, hu, hbu⟩ := hbI.2
    have h1 : φ c ≤ φ b := hlow ⟨b, ⟨hbI.1, hab, le_rfl⟩, rfl⟩
    have h2 := hanti ⟨hc, u, hu, hcb.trans_lt hbu⟩ hbI hcb
    simp only [Pi.zero_apply, zero_add]
    linarith
  obtain ⟨b0, hb0B, hb0⟩ := htop
  obtain ⟨a0, ha0, -⟩ := hBA b0 hb0B
  obtain ⟨x0, hx0, hfx0⟩ := hnoS a0 ha0
  have hx0a0 : x0 ≠ a0 := by rintro rfl; exact lt_irrefl _ hfx0
  have hmt : min x0 a0 < max x0 a0 := by
    rcases lt_or_gt_of_ne hx0a0 with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hpA : min x0 a0 ∈ A := by rcases min_choice x0 a0 with h | h <;> rw [h] <;> assumption
  have htA : max x0 a0 ∈ A := by rcases max_choice x0 a0 with h | h <;> rw [h] <;> assumption
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = min x0 a0 := ⟨_, rfl⟩
  obtain ⟨t0, ht0def⟩ : ∃ t : ℝ, t = max x0 a0 := ⟨_, rfl⟩
  rw [← hpdef, ← ht0def] at hmt
  rw [← hpdef] at hpA
  rw [← ht0def] at htA
  obtain ⟨p2, hp2def⟩ : ∃ q : ℝ, q = (p + t0) / 2 := ⟨_, rfl⟩
  have hp2A : p2 ∈ A := hAo.out hpA htA ⟨by linarith, by linarith⟩
  have hpI : p ∈ I'' := ⟨hpA, t0, htA, hmt⟩
  have hp2I : p2 ∈ I'' := ⟨hp2A, t0, htA, by linarith⟩
  have hbdd : BddBelow (φ '' I'') := by
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (φ p2 - φ p) / (p2 - p) := ⟨_, rfl⟩
    have hσ : σ ≤ 0 := by
      rw [hσdef]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hanti hpI hp2I (by linarith)])
        (by linarith)
    have hb0p2 := hb0 p2 hp2A
    refine ⟨φ p2 + σ * (b0 - p2), ?_⟩
    rintro _ ⟨t, ⟨ht, u, hu, htu⟩, rfl⟩
    have htb0 := hb0 t ht
    rcases le_or_gt t p2 with h | h
    · have := hanti ⟨ht, u, hu, htu⟩ hp2I h
      nlinarith
    · have hsl := hφ.slope_mono_adjacent hpA ht (show p < p2 by linarith) h
      rw [← hσdef, le_div_iff₀ (by linarith)] at hsl
      nlinarith
  have hLle : ∀ t ∈ I'', sInf (φ '' I'') ≤ φ t := fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩
  set L := sInf (φ '' I'') with hLdef
  have hLtop : ∀ β ∈ A, (¬ ∃ u ∈ A, β < u) → L ≤ φ β := by
    intro β hβ hQ
    push_neg at hQ
    obtain ⟨x, hx, hfx⟩ := hnoS β hβ
    have hxβ : x < β := lt_of_le_of_ne (hQ x hx) (by rintro rfl; exact lt_irrefl _ hfx)
    linarith [hLle x ⟨hx, β, hβ, hxβ⟩]
  have hε : ∀ ε > 0, ∀ z ∈ I'', ∃ w ∈ I'', z ≤ w ∧ φ w < L + ε := by
    intro ε hε z hz
    obtain ⟨_, ⟨w0, hw0, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (⟨φ z, z, hz, rfl⟩ : (φ '' I'').Nonempty) (show L < L + ε by linarith)
    rcases le_or_gt z w0 with h | h
    · exact ⟨w0, hw0, h, hlt⟩
    · exact ⟨z, hz, le_rfl, lt_of_le_of_lt (hanti hw0 hz h.le) hlt⟩
  have hmix : ∀ x ∈ B, (∃ u ∈ A, x < u) → ∀ y ∈ B, (¬ ∃ u ∈ A, y < u) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (if ∃ u ∈ A, a * x + b * y < u then φ (a * x + b * y) else L) ≤ a * φ x + b * L := by
    intro x hx hQx y hy hQy a b ha hb hab
    have hxA := hinA x hx hQx
    have hxI : x ∈ I'' := ⟨hxA, hQx⟩
    have hy' : ∀ u ∈ A, u ≤ y := by push_neg at hQy; exact hQy
    obtain ⟨ux, hux, hxux⟩ := hQx
    have hxy : x < y := hxux.trans_le (hy' ux hux)
    have ha' : a = 1 - b := by linarith
    split_ifs with hQz
    · have hzA := hinA _ (by simpa [smul_eq_mul] using hB hx hy ha hb hab) hQz
      have hzI : a * x + b * y ∈ I'' := ⟨hzA, hQz⟩
      have hxz : x ≤ a * x + b * y := by
        have : a * x + b * y - x = b * (y - x) := by rw [ha']; ring
        nlinarith [mul_nonneg hb (show 0 ≤ y - x by linarith)]
      refine le_of_forall_pos_le_add fun ε hεpos => ?_
      obtain ⟨w, hwI, hzw, hfw⟩ := hε ε hεpos _ hzI
      have hwy : w < y := lt_of_le_of_ne (hy' w hwI.1) (by
        rintro rfl; exact hQy hwI.2)
      have hfz : φ (a * x + b * y) ≤ a * φ x + b * φ w := by
        rcases (hxz.trans hzw).eq_or_lt with hxw | hxw
        · have : a * x + b * y = x := le_antisymm (hxw ▸ hzw) hxz
          rw [this, ← hxw, ← add_mul, hab, one_mul]
        · have h3 := ec1_three hφ hxA hwI.1 hxz hzw hxw
          have hmon := hanti hxI hwI (hxz.trans hzw)
          have e3 : (a * φ x + b * φ w) * (w - x) - ((w - (a * x + b * y)) * φ x +
              (a * x + b * y - x) * φ w) = b * (y - w) * (φ x - φ w) := by rw [ha']; ring
          have hkey : φ (a * x + b * y) * (w - x) ≤ (a * φ x + b * φ w) * (w - x) := by
            nlinarith [mul_nonneg (mul_nonneg hb (show 0 ≤ y - w by linarith))
              (show 0 ≤ φ x - φ w by linarith)]
          exact le_of_mul_le_mul_right hkey (by linarith)
      have : b * φ w ≤ b * (L + ε) := mul_le_mul_of_nonneg_left hfw.le hb
      have : b ≤ 1 := by linarith
      nlinarith
    · have := hLle x hxI
      have e : b * L = L - a * L := by rw [show b = 1 - a by linarith]; ring
      nlinarith [mul_nonneg ha (sub_nonneg.2 this)]
  have hG0 : ∀ x ∈ A, 0 ≤ (if ∃ u ∈ A, x < u then (0 : ℝ) else φ x - L) := by
    intro x hx; split_ifs with h
    · exact le_rfl
    · linarith [hLtop x hx h]
  refine ⟨fun a => if ∃ u ∈ A, a < u then 0 else φ a - L,
    fun b => if ∃ u ∈ A, b < u then φ b else L, ⟨hA, ?_⟩, ?_, ⟨hB, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases hQz : ∃ u ∈ A, a * x + b * y < u
    · rw [if_pos hQz]
      exact add_nonneg (mul_nonneg ha (hG0 x hx)) (mul_nonneg hb (hG0 y hy))
    · have hz' : ∀ u ∈ A, u ≤ a * x + b * y := by push_neg at hQz; exact hQz
      have hxz := hz' x hx
      have hyz := hz' y hy
      have hneg : a * (-x) + b * (-y) = -(a * x + b * y) := by ring
      have c := ec1_comb ha hb hab (neg_le_neg hxz) (neg_le_neg hyz) hneg
      by_cases hQx : ∃ u ∈ A, x < u
      · obtain ⟨u, hu, hxu⟩ := hQx
        have ha0 : a = 0 := c.1 (neg_lt_neg (hxu.trans_le (hz' u hu)))
        have hb1 : b = 1 := by linarith
        subst ha0; subst hb1; simp
      by_cases hQy : ∃ u ∈ A, y < u
      · obtain ⟨u, hu, hyu⟩ := hQy
        have hb0 : b = 0 := c.2 (neg_lt_neg (hyu.trans_le (hz' u hu)))
        have ha1 : a = 1 := by linarith
        subst hb0; subst ha1; simp
      push_neg at hQx hQy
      have hxy : x = y := le_antisymm (hQy x hx) (hQx y hy)
      subst hxy
      have : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
      rw [this, ← add_mul, hab, one_mul]
  · intro x hx y hy hxy
    simp only
    by_cases hQy : ∃ u ∈ A, y < u
    · obtain ⟨u, hu, hyu⟩ := hQy
      rw [if_pos ⟨u, hu, hxy.trans_lt hyu⟩, if_pos ⟨u, hu, hyu⟩]
    · rw [if_neg hQy]
      split_ifs with hQx
      · linarith [hLtop y hy hQy]
      · push_neg at hQx
        rw [le_antisymm hxy (hQx y hy)]
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases hQx : ∃ u ∈ A, x < u <;> by_cases hQy : ∃ u ∈ A, y < u
    · have hxA := hinA x hx hQx
      have hyA := hinA y hy hQy
      have hQz : ∃ u ∈ A, a * x + b * y < u := by
        obtain ⟨ux, hux, hxu⟩ := hQx
        obtain ⟨uy, huy, hyu⟩ := hQy
        rcases le_total x y with h | h
        · have e : a * x + b * y = y - a * (y - x) := by
            rw [show b = 1 - a by linarith]; ring
          exact ⟨uy, huy, by nlinarith [mul_nonneg ha (sub_nonneg.2 h)]⟩
        · have e : a * x + b * y = x - b * (x - y) := by
            rw [show a = 1 - b by linarith]; ring
          exact ⟨ux, hux, by nlinarith [mul_nonneg hb (sub_nonneg.2 h)]⟩
      rw [if_pos hQz, if_pos hQx, if_pos hQy]
      simpa [smul_eq_mul] using hφ.2 hxA hyA ha hb hab
    · rw [if_pos hQx, if_neg hQy]
      exact hmix x hx hQx y hy hQy a b ha hb hab
    · rw [if_neg hQx, if_pos hQy]
      have := hmix y hy hQy x hx hQx b a hb ha (by linarith)
      rw [show a * x + b * y = b * y + a * x by ring]
      linarith
    · have hQz : ¬ ∃ u ∈ A, a * x + b * y < u := by
        rintro ⟨u, hu, hzu⟩
        exact hQx ⟨u, hu, by
          by_contra h; push_neg at h
          have : u ≤ y := by by_contra h'; exact hQy ⟨u, hu, by linarith⟩
          have e : a * x + b * y - u = a * (x - u) + b * (y - u) := by linear_combination u * hab
          nlinarith [mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 this)]⟩
      rw [if_neg hQz, if_neg hQx, if_neg hQy, ← add_mul, hab, one_mul]
  · intro x hx y hy hxy
    simp only
    by_cases hQy : ∃ u ∈ A, y < u
    · obtain ⟨u, hu, hyu⟩ := hQy
      have hQx : ∃ u ∈ A, x < u := ⟨u, hu, hxy.trans_lt hyu⟩
      rw [if_pos hQx, if_pos ⟨u, hu, hyu⟩]
      exact hanti ⟨hinA x hx hQx, hQx⟩ ⟨hinA y hy ⟨u, hu, hyu⟩, u, hu, hyu⟩ hxy
    · rw [if_neg hQy]
      split_ifs with hQx
      · exact hLle x ⟨hinA x hx hQx, hQx⟩
      · exact le_rfl
  · rintro a ha b hb hab v ⟨⟨c, ⟨hc, hac, hcb⟩, rfl⟩, hlow⟩
    have hlow' : ∀ x ∈ A, a ≤ x → x ≤ b → φ c ≤ φ x := fun x hx h1 h2 =>
      hlow ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    dsimp only
    by_cases hQb : ∃ u ∈ A, b < u
    · obtain ⟨u, hu, hbu⟩ := hQb
      have hbA := hinA b hb ⟨u, hu, hbu⟩
      rw [if_pos ⟨u, hu, hab.trans_lt hbu⟩, if_pos ⟨u, hu, hbu⟩, zero_add]
      have h1 := hlow' b hbA hab le_rfl
      have h2 := hanti ⟨hc, u, hu, hcb.trans_lt hbu⟩ ⟨hbA, u, hu, hbu⟩ hcb
      linarith
    · have hb' : ∀ u ∈ A, u ≤ b := by push_neg at hQb; exact hQb
      by_cases hQa : ∃ u ∈ A, a < u
      · exfalso
        apply hno
        refine ⟨c, hc, fun x hx => ?_⟩
        rcases le_or_gt a x with hax | hax
        · exact hlow' x hx hax (hb' x hx)
        · have h1 := hlow' a ha le_rfl hab
          have h2 := hanti ⟨hx, a, ha, hax⟩ ⟨ha, hQa⟩ hax.le
          linarith
      · rw [if_neg hQa, if_neg hQb]
        push_neg at hQa
        have hca : c = a := le_antisymm (hQa c hc) hac
        rw [hca]; ring

theorem solution {A B : Set ℝ} {φ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B) (hAB : A ⊆ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hφ : ConvexOn ℝ A φ) :
    (∃ G H : ℝ → ℝ, AdditiveConvexity.IsKarushDecomposition A B φ G H) ∧
      ∀ S ∈ A, (∀ a ∈ A, φ S ≤ φ a) →
        AdditiveConvexity.IsKarushDecomposition A B φ (fun a => φ (max S a) - φ S)
            (fun b => φ (min S b)) ∧
          ∀ a ∈ A, ∀ b ∈ B, a ≤ b →
            IsLeast (φ '' (A ∩ Set.Icc a b)) (φ (max S a) - φ S + φ (min S b)) := by
  refine ⟨?_, fun S hS hmin => ec1_part2 hA hB hBA hφ hS hmin⟩
  by_cases hex : ∃ S ∈ A, ∀ a ∈ A, φ S ≤ φ a
  · obtain ⟨S, hS, hmin⟩ := hex
    exact ⟨_, _, (ec1_part2 hA hB hBA hφ hS hmin).1⟩
  rcases ec1_mono_or_anti hA hφ hex with h | h
  · exact ec1_caseM hA hB hBA hφ hex (ec1_mono_ext hA hφ h)
  · exact ec1_caseN hA hB hBA hφ hex (ec1_anti_ext hA hφ h)
