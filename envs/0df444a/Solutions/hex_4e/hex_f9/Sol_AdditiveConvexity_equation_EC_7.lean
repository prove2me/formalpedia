-- Prove2me | solution 1 for AdditiveConvexity.equation_EC_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:02:03.388677+00:00
-- url     : https://prove2.me/submissions/9cf4ec74-6247-4b2c-b0ec-4b719132934e

import Mathlib
import Definitions.hex_7b.hex_4b.Def_AdditiveConvexity_chainDomain
import Definitions.hex_87.hex_ba.Def_AdditiveConvexity_IncreasingInCoord
import Definitions.hex_c6.hex_c2.Def_AdditiveConvexity_IsAdditivelyConvexOn
import Definitions.hex_b4.hex_0c.Def_AdditiveConvexity_transformSet

open Set AdditiveConvexity

namespace EC7

/-- Infimum of `ψ` over the points of `A` at most `b`. -/
noncomputable def lowInf (A : Set ℝ) (ψ : ℝ → ℝ) (b : ℝ) : ℝ := sInf (ψ '' (A ∩ Iic b))

/-- Infimum of `ψ` over the points of `A` at least `a`. -/
noncomputable def upInf (A : Set ℝ) (ψ : ℝ → ℝ) (a : ℝ) : ℝ := sInf (ψ '' (A ∩ Ici a))

lemma lowInf_convex {A B : Set ℝ} {ψ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hψ : ConvexOn ℝ A ψ) (hne : ∀ b ∈ B, (A ∩ Iic b).Nonempty)
    (hbdd : ∀ b ∈ B, BddBelow (ψ '' (A ∩ Iic b))) :
    ConvexOn ℝ B (lowInf A ψ) ∧ AntitoneOn (lowInf A ψ) B := by
  refine ⟨⟨hB, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hxy => ?_⟩
  · simp only [smul_eq_mul]
    have hz : a * x + b * y ∈ B := by simpa [smul_eq_mul] using hB hx hy ha hb hab
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, ⟨t1, ht1, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ((hne x hx).image ψ)
      (show lowInf A ψ x < lowInf A ψ x + ε by linarith)
    obtain ⟨_, ⟨t2, ht2, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ((hne y hy).image ψ)
      (show lowInf A ψ y < lowInf A ψ y + ε by linarith)
    have hmem : a * t1 + b * t2 ∈ A := by simpa [smul_eq_mul] using hA ht1.1 ht2.1 ha hb hab
    have hle : a * t1 + b * t2 ≤ a * x + b * y := by
      have := ht1.2; have := ht2.2; simp only [mem_Iic] at *; nlinarith
    have h3 : lowInf A ψ (a * x + b * y) ≤ ψ (a * t1 + b * t2) :=
      csInf_le (hbdd _ hz) ⟨_, ⟨hmem, hle⟩, rfl⟩
    have h4 := hψ.2 ht1.1 ht2.1 ha hb hab
    simp only [smul_eq_mul] at h4
    have : a * ψ t1 + b * ψ t2 ≤ a * (lowInf A ψ x + ε) + b * (lowInf A ψ y + ε) := by
      have := mul_le_mul_of_nonneg_left h1.le ha
      have := mul_le_mul_of_nonneg_left h2.le hb
      linarith
    have e : a * (lowInf A ψ x + ε) + b * (lowInf A ψ y + ε) =
        a * lowInf A ψ x + b * lowInf A ψ y + ε := by
      linear_combination ε * hab
    linarith
  · exact csInf_le_csInf (hbdd y hy) ((hne x hx).image ψ)
      (image_mono fun t ht => ⟨ht.1, le_trans ht.2 hxy⟩)

lemma upInf_convex {A C : Set ℝ} {ψ : ℝ → ℝ} (hA : Convex ℝ A) (hC : Convex ℝ C)
    (hψ : ConvexOn ℝ A ψ) (hne : ∀ a ∈ C, (A ∩ Ici a).Nonempty)
    (hbdd : ∀ a ∈ C, BddBelow (ψ '' (A ∩ Ici a))) :
    ConvexOn ℝ C (upInf A ψ) ∧ MonotoneOn (upInf A ψ) C := by
  refine ⟨⟨hC, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hxy => ?_⟩
  · simp only [smul_eq_mul]
    have hz : a * x + b * y ∈ C := by simpa [smul_eq_mul] using hC hx hy ha hb hab
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, ⟨t1, ht1, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ((hne x hx).image ψ)
      (show upInf A ψ x < upInf A ψ x + ε by linarith)
    obtain ⟨_, ⟨t2, ht2, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ((hne y hy).image ψ)
      (show upInf A ψ y < upInf A ψ y + ε by linarith)
    have hmem : a * t1 + b * t2 ∈ A := by simpa [smul_eq_mul] using hA ht1.1 ht2.1 ha hb hab
    have hle : a * x + b * y ≤ a * t1 + b * t2 := by
      have := ht1.2; have := ht2.2; simp only [mem_Ici] at *; nlinarith
    have h3 : upInf A ψ (a * x + b * y) ≤ ψ (a * t1 + b * t2) :=
      csInf_le (hbdd _ hz) ⟨_, ⟨hmem, hle⟩, rfl⟩
    have h4 := hψ.2 ht1.1 ht2.1 ha hb hab
    simp only [smul_eq_mul] at h4
    have : a * ψ t1 + b * ψ t2 ≤ a * (upInf A ψ x + ε) + b * (upInf A ψ y + ε) := by
      have := mul_le_mul_of_nonneg_left h1.le ha
      have := mul_le_mul_of_nonneg_left h2.le hb
      linarith
    have e : a * (upInf A ψ x + ε) + b * (upInf A ψ y + ε) =
        a * upInf A ψ x + b * upInf A ψ y + ε := by
      linear_combination ε * hab
    linarith
  · exact csInf_le_csInf (hbdd x hx) ((hne y hy).image ψ)
      (image_mono fun t ht => ⟨ht.1, le_trans hxy ht.2⟩)

/-- Karush's decomposition with infima: `G a + H b` is the infimum of `ψ` on `A ∩ [a, b]`. -/
def IsInfKarush (A B : Set ℝ) (ψ G H : ℝ → ℝ) : Prop :=
  ConvexOn ℝ A G ∧ MonotoneOn G A ∧ ConvexOn ℝ B H ∧ AntitoneOn H B ∧
    ∀ a ∈ A, ∀ b ∈ B, a ≤ b → IsGLB (ψ '' (A ∩ Icc a b)) (G a + H b)

lemma infKarush_exists {A B : Set ℝ} {ψ : ℝ → ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (hψ : ConvexOn ℝ A ψ) :
    ∃ G H : ℝ → ℝ, IsInfKarush A B ψ G H := by
  have hAo : A.OrdConnected := hA.ordConnected
  have hneB : ∀ b ∈ B, (A ∩ Iic b).Nonempty := fun b hb => by
    obtain ⟨a, ha, hab⟩ := hBA b hb; exact ⟨a, ha, hab⟩
  have hneA : ∀ a ∈ A, (A ∩ Ici a).Nonempty := fun a ha => ⟨a, show a ∈ A ∩ Ici a from ⟨ha, mem_Ici.2 le_rfl⟩⟩
  by_cases h1 : BddBelow (ψ '' A)
  · -- bounded below: `G = upInf - L`, `H = lowInf`
    set L := sInf (ψ '' A)
    have hbl : ∀ b ∈ B, BddBelow (ψ '' (A ∩ Iic b)) := fun b _ =>
      h1.mono (image_mono inter_subset_left)
    have hbu : ∀ a ∈ A, BddBelow (ψ '' (A ∩ Ici a)) := fun a _ =>
      h1.mono (image_mono inter_subset_left)
    have hLt : ∀ t ∈ A, L ≤ ψ t := fun t ht => csInf_le h1 ⟨t, ht, rfl⟩
    obtain ⟨cl, al⟩ := lowInf_convex hA hB hψ hneB hbl
    obtain ⟨cu, mu⟩ := upInf_convex hA hA hψ hneA hbu
    refine ⟨fun a => upInf A ψ a - L, lowInf A ψ, ?_, ?_, cl, al, ?_⟩
    · have e : (fun a => upInf A ψ a - L) = upInf A ψ + fun _ => -L := by
        funext t; simp [sub_eq_add_neg]
      rw [e]; exact cu.add_const _
    · intro x hx y hy hxy; have := mu hx hy hxy; simp only; linarith
    intro a ha b hb hab
    have hLu : L ≤ upInf A ψ a :=
      le_csInf ((hneA a ha).image ψ) (by rintro _ ⟨t, ht, rfl⟩; exact hLt t ht.1)
    have hLw : L ≤ lowInf A ψ b :=
      le_csInf ((hneB b hb).image ψ) (by rintro _ ⟨t, ht, rfl⟩; exact hLt t ht.1)
    constructor
    · rintro _ ⟨t, ⟨ht, hat, htb⟩, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨_, ⟨r, hr, rfl⟩, hrL⟩ := exists_lt_of_csInf_lt
        (show (ψ '' A).Nonempty from ⟨_, t, ht, rfl⟩) (show L < L + ε by linarith)
      have hu : upInf A ψ a ≤ ψ t := csInf_le (hbu a ha) ⟨t, ⟨ht, hat⟩, rfl⟩
      have hw : lowInf A ψ b ≤ ψ t := csInf_le (hbl b hb) ⟨t, ⟨ht, htb⟩, rfl⟩
      rcases le_or_gt r b with hrb | hrb
      · have : lowInf A ψ b ≤ ψ r := csInf_le (hbl b hb) ⟨r, ⟨hr, hrb⟩, rfl⟩
        simp only; linarith
      · have : upInf A ψ a ≤ ψ r :=
          csInf_le (hbu a ha) ⟨r, ⟨hr, (hab.trans hrb.le : a ≤ r)⟩, rfl⟩
        simp only; linarith
    · intro m hm
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨_, ⟨p, hp, rfl⟩, hpu⟩ := exists_lt_of_csInf_lt ((hneA a ha).image ψ)
        (show upInf A ψ a < upInf A ψ a + ε by linarith)
      obtain ⟨_, ⟨q, hq, rfl⟩, hqw⟩ := exists_lt_of_csInf_lt ((hneB b hb).image ψ)
        (show lowInf A ψ b < lowInf A ψ b + ε by linarith)
      simp only
      by_cases hpb : p ≤ b
      · have := hm ⟨p, ⟨hp.1, hp.2, hpb⟩, rfl⟩; linarith
      by_cases hqa : a ≤ q
      · have := hm ⟨q, ⟨hq.1, hqa, hq.2⟩, rfl⟩; linarith
      push Not at hpb hqa
      have hmx := hψ.le_max_of_mem_Icc hq.1 hp.1 ⟨hqa.le, hab.trans hpb.le⟩
      have := hm ⟨a, ⟨ha, le_rfl, hab⟩, rfl⟩
      rcases le_total (ψ q) (ψ p) with h | h
      · rw [max_eq_right h] at hmx; linarith
      · rw [max_eq_left h] at hmx; linarith
  by_cases h2 : ∀ b ∈ B, BddBelow (ψ '' (A ∩ Iic b))
  · -- unbounded below towards the right end: `G = 0`, `H = lowInf`
    obtain ⟨cl, al⟩ := lowInf_convex hA hB hψ hneB h2
    refine ⟨0, lowInf A ψ, convexOn_const 0 hA, fun _ _ _ _ _ => le_rfl, cl, al, ?_⟩
    intro a ha b hb hab
    have hg : IsGLB (ψ '' (A ∩ Iic b)) (lowInf A ψ b) := isGLB_csInf ((hneB b hb).image ψ) (h2 b hb)
    have heq : lowerBounds (ψ '' (A ∩ Icc a b)) = lowerBounds (ψ '' (A ∩ Iic b)) := by
      apply Subset.antisymm _ (lowerBounds_mono_set (image_mono fun t (ht : t ∈ A ∩ Icc a b) => (⟨ht.1, ht.2.2⟩ : t ∈ A ∩ Iic b)))
      intro m hm
      rintro _ ⟨t, ⟨ht, htb⟩, rfl⟩
      rcases le_or_gt a t with hat | hat
      · exact hm ⟨t, ⟨ht, hat, htb⟩, rfl⟩
      obtain ⟨M, hM⟩ := h2 b hb
      obtain ⟨_, ⟨p, hp, rfl⟩, hpM⟩ := not_bddBelow_iff.1 h1 (min (ψ a) M)
      have hpb : b < p := by
        by_contra hcon; push Not at hcon
        have := hM ⟨p, ⟨hp, hcon⟩, rfl⟩
        linarith [min_le_right (ψ a) M]
      have hmx := hψ.le_max_of_mem_Icc ht hp ⟨hat.le, hab.trans hpb.le⟩
      have hpa : ψ p < ψ a := lt_of_lt_of_le hpM (min_le_left _ _)
      have : ψ a ≤ ψ t := by
        rcases le_total (ψ t) (ψ p) with h | h
        · rw [max_eq_right h] at hmx; linarith
        · rwa [max_eq_left h] at hmx
      exact (hm ⟨a, ⟨ha, le_rfl, hab⟩, rfl⟩).trans this
    show IsGreatest _ _
    rw [heq, Pi.zero_apply, zero_add]
    exact hg
  · -- unbounded below towards the left end: `ψ` is monotone, `G = ψ`, `H = 0`
    push Not at h2
    obtain ⟨b0, hb0, hnb⟩ := h2
    have hmon : ∀ a ∈ A, ∀ t ∈ A, a ≤ t → ψ a ≤ ψ t := by
      intro a ha t ht hat
      by_contra hlt; push Not at hlt
      have hat' : a < t := lt_of_le_of_ne hat (by rintro rfl; exact lt_irrefl _ hlt)
      apply hnb
      set σ := (ψ t - ψ a) / (t - a)
      have hσ : σ * (t - a) = ψ t - ψ a := by
        simp only [σ]; exact div_mul_cancel₀ _ (sub_pos.2 hat').ne'
      set mid := (a + t) / 2
      have hmid : mid ∈ A := hAo.out ha ht ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
      refine ⟨min (min (ψ a) (2 * ψ mid - ψ a)) (ψ t + (b0 - t) * σ), ?_⟩
      rintro _ ⟨s, ⟨hs, hsb⟩, rfl⟩
      simp only [mem_Iic] at hsb
      rcases le_total s a with hsa | hsa
      · have hmx := hψ.le_max_of_mem_Icc hs ht ⟨hsa, hat⟩
        have : ψ a ≤ ψ s := by
          rcases le_total (ψ s) (ψ t) with h | h
          · rw [max_eq_right h] at hmx; linarith
          · rwa [max_eq_left h] at hmx
        exact (min_le_left _ _).trans ((min_le_left _ _).trans this)
      rcases le_total s t with hst | hst
      · have hs' : a + t - s ∈ A := hAo.out ha ht ⟨by linarith, by linarith⟩
        have hmx := hψ.le_max_of_mem_Icc ha ht (show a + t - s ∈ Icc a t from ⟨by linarith, by linarith⟩)
        rw [max_eq_left hlt.le] at hmx
        have hc := hψ.2 hs hs' (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
          (by norm_num)
        simp only [smul_eq_mul] at hc
        have : (1/2 : ℝ) * s + 1/2 * (a + t - s) = mid := by simp only [mid]; ring
        rw [this] at hc
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
      · have h3 := hψ.le_max_of_mem_Icc ha hs ⟨hat, hst⟩
        -- three-point convexity on `a ≤ t ≤ s`
        have hd : 0 < s - a := by linarith
        have hc := hψ.2 ha hs (show 0 ≤ (s - t) / (s - a) from div_nonneg (by linarith) hd.le)
          (show 0 ≤ (t - a) / (s - a) from div_nonneg (by linarith) hd.le)
          (by field_simp; ring)
        simp only [smul_eq_mul] at hc
        have e : (s - t) / (s - a) * a + (t - a) / (s - a) * s = t := by field_simp; ring
        rw [e] at hc
        have hc' : ψ t * (s - a) ≤ (s - t) * ψ a + (t - a) * ψ s := by
          have := mul_le_mul_of_nonneg_right hc hd.le
          calc ψ t * (s - a) ≤ ((s - t) / (s - a) * ψ a + (t - a) / (s - a) * ψ s) * (s - a) :=
                this
            _ = (s - t) * ψ a + (t - a) * ψ s := by field_simp
        have hta : 0 < t - a := by linarith
        have : ψ t + (b0 - t) * σ ≤ ψ s := by
          have key : (ψ t + (b0 - t) * σ) * (t - a) ≤ ψ s * (t - a) := by
            have : (ψ t + (b0 - t) * σ) * (t - a) = ψ t * (t - a) + (b0 - t) * (ψ t - ψ a) := by
              rw [add_mul, mul_assoc, hσ]
            rw [this]
            nlinarith
          exact le_of_mul_le_mul_right key hta
        exact (min_le_right _ _).trans this
    refine ⟨ψ, 0, hψ, fun x hx y hy hxy => hmon x hx y hy hxy, convexOn_const 0 hB,
      fun _ _ _ _ _ => le_rfl, ?_⟩
    intro a ha b hb hab
    rw [Pi.zero_apply, add_zero]
    refine IsLeast.isGLB ⟨⟨a, ⟨ha, le_rfl, hab⟩, rfl⟩, ?_⟩
    rintro _ ⟨t, ⟨ht, hat, -⟩, rfl⟩
    exact hmon a ha t ht hat

open Classical in
noncomputable def kG (A B : Set ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  if h : ∃ G H : ℝ → ℝ, IsInfKarush A B ψ G H then h.choose else 0

open Classical in
noncomputable def kH (A B : Set ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  if h : ∃ G H : ℝ → ℝ, IsInfKarush A B ψ G H then h.choose_spec.choose else 0

lemma kGH_spec {A B : Set ℝ} {ψ : ℝ → ℝ} (h : ∃ G H : ℝ → ℝ, IsInfKarush A B ψ G H) :
    IsInfKarush A B ψ (kG A B ψ) (kH A B ψ) := by
  classical
  simp only [kG, kH, dif_pos h]; exact h.choose_spec.choose_spec

/-- The upper closure of `I` as a set. -/
def UC (I : Set ℝ) : Set ℝ := (upperClosure I : Set ℝ)

lemma UC_convex (I : Set ℝ) : Convex ℝ (UC I) := (upperClosure I).upper.ordConnected.convex

lemma mem_UC {I : Set ℝ} {t : ℝ} : t ∈ UC I ↔ ∃ a ∈ I, a ≤ t := mem_upperClosure

/-- Stage domains: `I` at stage `0`, the upper closure of `I` afterwards. -/
def As (I : Set ℝ) : ℕ → Set ℝ
  | 0 => I
  | _ + 1 => UC I

noncomputable def hs (I : Set ℝ) (φ : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => kH I (UC I) (φ 0)
  | i + 1 => kH (UC I) (UC I) (φ (i + 1) + hs I φ i)

noncomputable def ψs (I : Set ℝ) (φ : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => φ 0
  | i + 1 => φ (i + 1) + hs I φ i

noncomputable def gs (I : Set ℝ) (φ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ → ℝ := kG (As I i) (UC I) (ψs I φ i)

lemma hs_eq (I : Set ℝ) (φ : ℕ → ℝ → ℝ) (i : ℕ) : hs I φ i = kH (As I i) (UC I) (ψs I φ i) := by
  cases i <;> rfl

lemma As_convex {I : Set ℝ} (hI : Convex ℝ I) : ∀ i, Convex ℝ (As I i)
  | 0 => hI
  | _ + 1 => UC_convex I

lemma stage_karush {I : Set ℝ} (hI : Convex ℝ I) {φ : ℕ → ℝ → ℝ} (h0 : ConvexOn ℝ I (φ 0))
    (hc : ∀ i, ConvexOn ℝ (UC I) (φ (i + 1))) :
    ∀ i, IsInfKarush (As I i) (UC I) (ψs I φ i) (gs I φ i) (hs I φ i) := by
  intro i
  induction i with
  | zero =>
    rw [hs_eq]
    exact kGH_spec (infKarush_exists hI (UC_convex I) (fun b hb => mem_UC.1 hb) h0)
  | succ i ih =>
    rw [hs_eq]
    exact kGH_spec (infKarush_exists (UC_convex I) (UC_convex I)
      (fun b hb => ⟨b, hb, le_rfl⟩) ((hc i).add ih.2.2.1))

def feas (I : Set ℝ) (i : ℕ) (a : ℕ → ℝ) (U : Set ℝ) : Set (ℕ → ℝ) :=
  {z | z 0 ∈ I ∧ (∀ j < i, z j ≤ z (j + 1)) ∧ z i ∈ U ∧ ∀ j ≤ i, a j ≤ z j}

def val (φ : ℕ → ℝ → ℝ) (i : ℕ) (z : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (i + 1), φ j (z j)

noncomputable def csum (I : Set ℝ) (φ : ℕ → ℝ → ℝ) (i : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), gs I φ j (a j)

def Adm (I : Set ℝ) (i : ℕ) (a : ℕ → ℝ) : Prop := a 0 ∈ I ∧ ∀ j < i, a j ≤ a (j + 1)

lemma Adm.le {I : Set ℝ} {i : ℕ} {a : ℕ → ℝ} (h : Adm I i a) : ∀ j ≤ i, a 0 ≤ a j := by
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (ih (by omega)).trans (h.2 j (by omega))

lemma Adm.mem {I : Set ℝ} {i : ℕ} {a : ℕ → ℝ} (h : Adm I i a) {t : ℝ} {j : ℕ} (hj : j ≤ i)
    (ht : a j ≤ t) : t ∈ UC I := mem_UC.2 ⟨a 0, h.1, (h.le j hj).trans ht⟩

lemma glb_shift {S T : Set ℝ} {c : ℝ} (h : ∀ m, m ∈ lowerBounds S ↔ m - c ∈ lowerBounds T)
    {v : ℝ} (hT : IsGLB T v) : IsGLB S (c + v) :=
  ⟨(h _).2 (by simpa using hT.1), fun m hm => by have := hT.2 ((h m).1 hm); linarith⟩

lemma glb_shift' {S T : Set ℝ} {c : ℝ} (h : ∀ m, m ∈ lowerBounds S ↔ m - c ∈ lowerBounds T)
    {w : ℝ} (hS : IsGLB S w) : IsGLB T (w - c) :=
  ⟨(h w).1 hS.1, fun m hm => by
    have := hS.2 ((h (m + c)).2 (by simpa using hm)); linarith⟩

lemma val_succ_update (φ : ℕ → ℝ → ℝ) (i : ℕ) (z : ℕ → ℝ) (t : ℝ) :
    val φ (i + 1) (Function.update z (i + 1) t) = val φ i z + φ (i + 1) t := by
  unfold val
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by simp at hj; omega)]

lemma step_lb {I : Set ℝ} {φ : ℕ → ℝ → ℝ} {i : ℕ} {a : ℕ → ℝ} (ha : Adm I (i + 1) a)
    (U : Set ℝ)
    (ih : ∀ t, a i ≤ t → IsGLB (val φ i '' feas I i a (Iic t)) (csum I φ i a + hs I φ i t)) :
    ∀ m, m ∈ lowerBounds (val φ (i + 1) '' feas I (i + 1) a U) ↔
      m - csum I φ i a ∈ lowerBounds (ψs I φ (i + 1) '' (UC I ∩ Ici (a (i + 1)) ∩ U)) := by
  have hai : a i ≤ a (i + 1) := ha.2 i (by omega)
  intro m
  constructor
  · intro hm
    rintro _ ⟨t, ⟨⟨htB, hat⟩, htU⟩, rfl⟩
    simp only [mem_Ici] at hat
    have hlb : m - φ (i + 1) t ∈ lowerBounds (val φ i '' feas I i a (Iic t)) := by
      rintro _ ⟨z, ⟨hz0, hzc, hzi, hza⟩, rfl⟩
      have hmem : Function.update z (i + 1) t ∈ feas I (i + 1) a U := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hz0
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hzc j hj
          · rw [Function.update_of_ne (by omega), Function.update_self]; exact hzi
        · rw [Function.update_self]; exact htU
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
          · rw [Function.update_of_ne (by omega)]; exact hza j (by omega)
          · rw [Function.update_self]; exact hat
      have := hm ⟨_, hmem, rfl⟩
      rw [val_succ_update] at this
      linarith
    have := (ih t (hai.trans hat)).2 hlb
    show m - csum I φ i a ≤ φ (i + 1) t + hs I φ i t
    linarith
  · intro hm
    rintro _ ⟨z, ⟨hz0, hzc, hzU, hza⟩, rfl⟩
    have hmem : z ∈ feas I i a (Iic (z (i + 1))) :=
      ⟨hz0, fun j hj => hzc j (by omega), hzc i (by omega), fun j hj => hza j (by omega)⟩
    have hat : a (i + 1) ≤ z (i + 1) := hza (i + 1) le_rfl
    have h1 := (ih (z (i + 1)) (hai.trans hat)).1 ⟨z, hmem, rfl⟩
    have h2 := hm ⟨z (i + 1), ⟨⟨ha.mem le_rfl hat, hat⟩, hzU⟩, rfl⟩
    simp only [ψs, Pi.add_apply] at h2
    have e : val φ (i + 1) z = val φ i z + φ (i + 1) (z (i + 1)) := by
      unfold val; rw [Finset.sum_range_succ]
    rw [e]; linarith

lemma stage_glb {I : Set ℝ} (hI : Convex ℝ I) {φ : ℕ → ℝ → ℝ} (h0 : ConvexOn ℝ I (φ 0))
    (hc : ∀ i, ConvexOn ℝ (UC I) (φ (i + 1))) :
    ∀ i (a : ℕ → ℝ), Adm I i a → ∀ y, a i ≤ y →
      IsGLB (val φ i '' feas I i a (Iic y)) (csum I φ i a + hs I φ i y) := by
  have hK := stage_karush hI h0 hc
  intro i
  induction i with
  | zero =>
    intro a ha y hy
    have e : val φ 0 '' feas I 0 a (Iic y) = ψs I φ 0 '' (As I 0 ∩ Icc (a 0) y) := by
      ext v; constructor
      · rintro ⟨z, ⟨hz0, -, hzy, hza⟩, rfl⟩
        exact ⟨z 0, ⟨hz0, hza 0 le_rfl, hzy⟩, by simp [val, ψs]⟩
      · rintro ⟨t, ⟨ht, hat, hty⟩, rfl⟩
        refine ⟨fun _ => t, ⟨ht, fun j hj => by omega, hty, fun j hj => ?_⟩, by simp [val, ψs]⟩
        obtain rfl : j = 0 := by omega
        exact hat
    rw [e, show csum I φ 0 a = gs I φ 0 (a 0) by simp [csum]]
    exact (hK 0).2.2.2.2 (a 0) ha.1 y (ha.mem le_rfl hy) hy
  | succ i ih =>
    intro a ha y hy
    have ha' : Adm I i a := ⟨ha.1, fun j hj => ha.2 j (by omega)⟩
    have hlb := step_lb ha (Iic y) (fun t ht => ih a ha' t ht)
    have e : UC I ∩ Ici (a (i + 1)) ∩ Iic y = As I (i + 1) ∩ Icc (a (i + 1)) y := by
      ext t; simp only [As, mem_inter_iff, mem_Ici, mem_Iic, mem_Icc]; tauto
    rw [e] at hlb
    have hg := glb_shift hlb ((hK (i + 1)).2.2.2.2 (a (i + 1)) (ha.mem le_rfl le_rfl) y
      (ha.mem le_rfl hy) hy)
    have ec : csum I φ (i + 1) a = csum I φ i a + gs I φ (i + 1) (a (i + 1)) := by
      unfold csum; rw [Finset.sum_range_succ]
    rw [ec, add_assoc]
    exact hg

def ext {n : ℕ} (x : Fin (n + 1) → ℝ) (j : ℕ) : ℝ := if h : j < n + 1 then x ⟨j, h⟩ else 0

lemma ext_val {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ext x i.val = x i := by
  simp [ext, i.isLt]

noncomputable def phiN {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  if h : j < n + 1 then φ ⟨j, h⟩ else 0

lemma phiN_val {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : phiN φ i.val = φ i := by
  simp [phiN, i.isLt]

lemma proj_eq {I : Set ℝ} {n : ℕ} (i : Fin (n + 1)) :
    (fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n = As I i.val := by
  ext t; constructor
  · rintro ⟨x, ⟨hx0, hxm⟩, rfl⟩
    rcases i with ⟨_ | j, hj⟩
    · exact hx0
    · exact mem_UC.2 ⟨x 0, hx0, hxm (Fin.zero_le _)⟩
  · intro ht
    rcases i with ⟨_ | j, hj⟩
    · exact ⟨fun _ => t, ⟨ht, monotone_const⟩, rfl⟩
    · obtain ⟨α, hα, hαt⟩ := mem_UC.1 (show t ∈ UC I from ht)
      refine ⟨fun l => if l.val = 0 then α else t, ⟨by simpa using hα, ?_⟩, by simp⟩
      intro l l' hll'
      have := Fin.le_def.1 hll'
      simp only
      split_ifs <;> first | exact le_rfl | exact hαt | (exfalso; omega)

lemma sum_fin_range {n k : ℕ} (hk : k ≤ n) (F : ℕ → ℝ) :
    ∑ i : Fin (n + 1) with i.val ≤ k, F i.val = ∑ j ∈ Finset.range (k + 1), F j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j ≤ k then F j else 0),
    ← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Running minimum. -/
def Mrec (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0
  | j + 1 => min (Mrec d j) (d (j + 1))

lemma Mrec_le (d : ℕ → ℝ) : ∀ j, Mrec d j ≤ d j
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

lemma Mrec_anti (d : ℕ → ℝ) : Antitone (Mrec d) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

lemma Mrec_nonneg (d : ℕ → ℝ) (k : ℕ) (h : ∀ j ≤ k, 0 ≤ d j) : ∀ j ≤ k, 0 ≤ Mrec d j := by
  intro j hj
  induction j with
  | zero => exact h 0 hj
  | succ j ih => exact le_min (ih (by omega)) (h _ hj)

lemma phi_mono {n k : ℕ} {I : Set ℝ} {f : (Fin (n + 1) → ℝ) → ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    (i : Fin (n + 1)) (hi1 : 1 ≤ i.val) (hik : i.val ≤ k) : MonotoneOn (φ i) (UC I) := by
  intro s hs s' _ hss'
  obtain ⟨α, hα, hαs⟩ := mem_UC.1 hs
  set x : Fin (n + 1) → ℝ := fun j => if j.val = 0 then α else if j.val ≤ i.val then s else s'
  set x' := Function.update x i s'
  have hx : x ∈ chainDomain I n := by
    refine ⟨by simpa [x] using hα, fun l l' hll' => ?_⟩
    have := Fin.le_def.1 hll'
    simp only [x]
    split_ifs <;> first | exact le_rfl | linarith | (exfalso; omega)
  have hx' : x' ∈ chainDomain I n := by
    refine ⟨?_, fun l l' hll' => ?_⟩
    · have h0i : (0 : Fin (n + 1)) ≠ i := by intro h; rw [← h] at hi1; simp at hi1
      simp only [x']; rw [Function.update_of_ne h0i]; exact hx.1
    have := Fin.le_def.1 hll'
    simp only [x', Function.update_apply, x]
    have hne : ∀ l : Fin (n + 1), l = i ↔ l.val = i.val := fun l => Fin.ext_iff
    simp only [hne]
    split_ifs <;> first | exact le_rfl | linarith | (exfalso; omega)
  have h := hmono i hi1 hik x hx x' hx' (fun j hj => by simp [x', Function.update_of_ne hj])
    (by simp only [x', Function.update_self, x]; split_ifs <;> linarith)
  rw [hφ.2 x hx, hφ.2 x' hx', ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have e : ∑ j ∈ Finset.univ.erase i, φ j (x' j) = ∑ j ∈ Finset.univ.erase i, φ j (x j) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [x']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e] at h
  simp only [x', Function.update_self] at h
  have hxi : x i = s := by simp only [x]; split_ifs <;> first | rfl | (exfalso; omega)
  rw [hxi] at h
  linarith

lemma f_split {n k : ℕ} (hkn : k ≤ n) {I : Set ℝ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    {x z : Fin (n + 1) → ℝ} (hz : z ∈ chainDomain I n) (hzx : ∀ i : Fin (n + 1), k < i.val → z i = x i) :
    f z = val (phiN φ) k (ext z) + ∑ i : Fin (n + 1) with k < i.val, φ i (x i) := by
  rw [hφ.2 z hz, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val ≤ k)]
  congr 1
  · rw [val, ← sum_fin_range hkn]
    exact Finset.sum_congr rfl fun i _ => by rw [phiN_val, ext_val]
  · simp only [not_le]
    exact Finset.sum_congr rfl fun i hi => by rw [hzx i (Finset.mem_filter.1 hi).2]

lemma dominate {n k : ℕ} (hkn : k ≤ n) {I : Set ℝ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    {x z : Fin (n + 1) → ℝ} (hx : x ∈ chainDomain I n) (hz : z ∈ chainDomain I n)
    (hzx : ∀ i : Fin (n + 1), k < i.val → z i = x i)
    (hxz : ∀ i : Fin (n + 1), i.val ≤ k → x i ≤ z i) :
    ∃ z' ∈ transformSet I k x, f z' ≤ f z := by
  set d : ℕ → ℝ := fun j => ext z j - ext x j
  have hd : ∀ i : Fin (n + 1), d i.val = z i - x i := fun i => by simp only [d, ext_val]
  have hd0 : ∀ j ≤ k, 0 ≤ d j := fun j hj => by
    have := hd ⟨j, by omega⟩; simp only at this; rw [this]
    exact sub_nonneg.2 (hxz ⟨j, by omega⟩ hj)
  set z' : Fin (n + 1) → ℝ := fun i => if i.val ≤ k then x i + Mrec d i.val else z i
  have hz'0 : ∀ i : Fin (n + 1), i.val = 0 → z' i = z i := fun i hi => by
    simp only [z', show i.val ≤ k by omega, if_true]
    have : Mrec d i.val = d i.val := by rw [hi]; rfl
    rw [this, hd]; ring
  have hz'le : ∀ i : Fin (n + 1), z' i ≤ z i := fun i => by
    simp only [z']; split_ifs
    · have := Mrec_le d i.val; rw [hd] at this; linarith
    · exact le_rfl
  have hmon : Monotone z' := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    have hc : (Fin.castSucc i).val = i.val := Fin.val_castSucc i
    have hs : (i.succ).val = i.val + 1 := Fin.val_succ i
    have hzm := hz.2 (Fin.castSucc_lt_succ (i := i)).le
    have hxm := hx.2 (Fin.castSucc_lt_succ (i := i)).le
    by_cases h1 : i.val + 1 ≤ k
    · simp only [z', hc, hs, show i.val ≤ k by omega, h1, if_true]
      show x (Fin.castSucc i) + Mrec d i.val ≤ x i.succ + min (Mrec d i.val) (d (i.val + 1))
      have e1 := hd (Fin.castSucc i); rw [hc] at e1
      have e2 := hd i.succ; rw [hs] at e2
      have := Mrec_le d i.val
      rw [← min_add_add_left]
      exact le_min (by linarith) (by linarith)
    · have := hz'le (Fin.castSucc i)
      have e : z' i.succ = z i.succ := by simp only [z', hs, h1, if_false]
      rw [e]; linarith
  have hz'V : z' ∈ chainDomain I n := ⟨by rw [hz'0 0 rfl]; exact hz.1, hmon⟩
  refine ⟨z', ⟨hz'V, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩, ?_⟩
  · simp only [z', show ¬ i.val ≤ k by omega, if_false]; exact hzx i hi
  · simp only [z', hi, if_true]
    have := Mrec_nonneg d k hd0 i.val hi; linarith
  · have hi : i.val ≤ k := le_trans (Fin.le_def.1 hij) hj
    simp only [z', hi, hj, if_true]
    have := Mrec_anti d (Fin.le_def.1 hij); linarith
  · rw [hφ.2 z' hz'V, hφ.2 z hz]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h0 : i.val = 0
    · rw [hz'0 i h0]
    by_cases hk : i.val ≤ k
    · have hUC : ∀ w ∈ chainDomain I n, w i ∈ UC I := fun w hw =>
        mem_UC.2 ⟨w 0, hw.1, hw.2 (Fin.zero_le _)⟩
      exact phi_mono hφ hmono i (by omega) hk (hUC z' hz'V) (hUC z hz) (hz'le i)
    · simp only [z', hk, if_false]; exact le_rfl

lemma conv {n k : ℕ} (hkn : k ≤ n) {I : Set ℝ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ chainDomain I n) (U : Set ℝ)
    (hU : ∀ t, t ∈ U ↔ ∀ h : k < n, t ≤ x ⟨k + 1, by omega⟩) :
    ∀ m, m ∈ lowerBounds (f '' transformSet I k x) ↔
      m - ∑ i : Fin (n + 1) with k < i.val, φ i (x i) ∈
        lowerBounds (val (phiN φ) k '' feas I k (ext x) U) := by
  intro m
  constructor
  · intro hm
    rintro _ ⟨w, ⟨hw0, hwc, hwU, hwa⟩, rfl⟩
    set z : Fin (n + 1) → ℝ := fun i => if i.val ≤ k then w i.val else x i
    have hzV : z ∈ chainDomain I n := by
      refine ⟨by simpa [z] using hw0, ?_⟩
      rw [Fin.monotone_iff_le_succ]
      intro i
      have hc : (Fin.castSucc i).val = i.val := Fin.val_castSucc i
      have hs : (i.succ).val = i.val + 1 := Fin.val_succ i
      simp only [z, hc, hs]
      split_ifs with h1 h2 h2
      · exact hwc i.val (by omega)
      · have hk : k < n := by omega
        obtain rfl : i.val = k := by omega
        have := (hU _).1 hwU hk
        have e : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext hs
        rw [e]; exact this
      · exfalso; omega
      · exact hx.2 (Fin.castSucc_lt_succ (i := i)).le
    have hzx : ∀ i : Fin (n + 1), k < i.val → z i = x i := fun i hi => by
      simp only [z, show ¬ i.val ≤ k by omega, if_false]
    obtain ⟨z', hz', hle⟩ := dominate hkn hφ hmono hx hzV hzx (fun i hi => by
      simp only [z, hi, if_true]; have := hwa i.val hi; rwa [ext_val] at this)
    have h1 := hm ⟨z', hz', rfl⟩
    rw [f_split hkn hφ hzV hzx] at hle
    have e : val (phiN φ) k (ext z) = val (phiN φ) k w :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ k := by simp at hj; omega
        simp [ext, z, show j < n + 1 by omega, hj']
    rw [e] at hle
    linarith
  · intro hm
    rintro _ ⟨z, ⟨hzV, hzx, hzn, -⟩, rfl⟩
    have he : ∀ (y : Fin (n + 1) → ℝ) (j : ℕ) (h : j < n + 1), ext y j = y ⟨j, h⟩ :=
      fun y j h => dif_pos h
    have hmem : ext z ∈ feas I k (ext x) U := by
      refine ⟨?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
      · rw [he z 0 (by omega)]; exact hzV.1
      · rw [he z j (by omega), he z (j + 1) (by omega)]
        exact hzV.2 (Fin.mk_le_mk.2 (by omega))
      · rw [hU]; intro hk
        rw [he z k (by omega), ← hzx ⟨k + 1, by omega⟩ (by simp)]
        exact hzV.2 (Fin.mk_le_mk.2 (by omega))
      · rw [he z j (by omega), he x j (by omega)]
        have := hzn ⟨j, by omega⟩ hj; linarith
    have h1 := hm ⟨_, hmem, rfl⟩
    rw [f_split hkn hφ hzV hzx]
    linarith

lemma adm_ext {n : ℕ} {I : Set ℝ} {x : Fin (n + 1) → ℝ} (hx : x ∈ chainDomain I n) {i : ℕ}
    (hi : i ≤ n) : Adm I i (ext x) := by
  refine ⟨by rw [ext, dif_pos (by omega)]; exact hx.1, fun j hj => ?_⟩
  rw [ext, dif_pos (by omega), ext, dif_pos (by omega)]
  exact hx.2 (Fin.mk_le_mk.2 (by omega))

theorem main {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {f g : (Fin (n + 1) → ℝ) → ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    (hg : ∀ x ∈ chainDomain I n, IsLeast (f '' transformSet I k x) (g x)) :
    ∃ (G : Fin (n + 1) → ℝ → ℝ) (H : ℝ → ℝ),
      (∀ i : Fin (n + 1), i.val ≤ k →
        ConvexOn ℝ ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n) (G i) ∧
          MonotoneOn (G i) ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n)) ∧
      ConvexOn ℝ (upperClosure I : Set ℝ) H ∧ AntitoneOn H (upperClosure I : Set ℝ) ∧
      ∀ x ∈ chainDomain I n,
        g x = ∑ i : Fin (n + 1) with i.val ≤ k, G i (x i) +
            (if h : k < n then H (x ⟨k + 1, by omega⟩) else 0) +
          ∑ i : Fin (n + 1) with k < i.val, φ i (x i) := by
  set ψ := phiN φ with hψdef
  have hBc := UC_convex I
  have h0 : ConvexOn ℝ I (ψ 0) := by
    have h := hφ.1 0
    have e := phiN_val φ 0
    rw [proj_eq] at h
    simp only [Fin.val_zero] at h e
    rw [hψdef, e]; exact h
  have hc : ∀ i, ConvexOn ℝ (UC I) (ψ (i + 1)) := by
    intro i
    by_cases h : i + 1 < n + 1
    · have hh := hφ.1 ⟨i + 1, h⟩
      rw [proj_eq] at hh
      have e : ψ (i + 1) = φ ⟨i + 1, h⟩ := phiN_val φ ⟨i + 1, h⟩
      rw [e]; exact hh
    · have e : ψ (i + 1) = 0 := by simp [hψdef, phiN, h]
      rw [e]; exact convexOn_const 0 hBc
  have hK := stage_karush hI h0 hc
  have hS := stage_glb hI h0 hc
  have hGK : ∀ i : Fin (n + 1),
      ConvexOn ℝ ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n) (gs I ψ i.val) ∧
        MonotoneOn (gs I ψ i.val) ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n) := by
    intro i; rw [proj_eq]; exact ⟨(hK i.val).1, (hK i.val).2.1⟩
  have hcs : ∀ (x : Fin (n + 1) → ℝ) (G' : ℕ → ℝ → ℝ),
      ∑ i : Fin (n + 1) with i.val ≤ k, G' i.val (x i) =
        ∑ j ∈ Finset.range (k + 1), G' j (ext x j) := by
    intro x G'
    rw [← sum_fin_range hkn]
    exact Finset.sum_congr rfl fun i _ => by rw [ext_val]
  by_cases hk : k < n
  · refine ⟨fun i => gs I ψ i.val, hs I ψ k, fun i _ => hGK i, (hK k).2.2.1, (hK k).2.2.2.1, ?_⟩
    intro x hx
    set y := x ⟨k + 1, by omega⟩
    have hU : ∀ t, t ∈ Iic y ↔ ∀ h : k < n, t ≤ x ⟨k + 1, by omega⟩ :=
      fun t => ⟨fun h _ => h, fun h => h hk⟩
    have h1 := glb_shift' (conv hkn hφ hmono hx (Iic y) hU) (hg x hx).isGLB
    have hay : ext x k ≤ y := by
      rw [ext, dif_pos (by omega)]; exact hx.2 (Fin.mk_le_mk.2 (by omega))
    have h2 := hS k (ext x) (adm_ext hx hkn) y hay
    have := h1.unique h2
    rw [dif_pos hk, hcs x (fun j => gs I ψ j)]
    simp only [csum] at this
    linarith
  · have hkn' : k = n := by omega
    subst hkn'
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hU : ∀ t, t ∈ (univ : Set ℝ) ↔ ∀ h : m + 1 < m + 1, t ≤ 0 :=
      fun t => ⟨fun _ h => absurd h (lt_irrefl _), fun _ => mem_univ t⟩
    have key : ∀ x ∈ chainDomain I (m + 1),
        IsGLB (ψs I ψ (m + 1) '' (UC I ∩ Ici (ext x (m + 1))))
          (g x - ∑ i : Fin (m + 2) with m + 1 < i.val, φ i (x i) - csum I ψ m (ext x)) := by
      intro x hx
      have hU' : ∀ t, t ∈ (univ : Set ℝ) ↔
          ∀ h : m + 1 < m + 1, t ≤ x ⟨m + 1 + 1, by omega⟩ :=
        fun t => ⟨fun _ h => absurd h (lt_irrefl _), fun _ => mem_univ t⟩
      have h1 := glb_shift' (conv hkn hφ hmono hx univ hU') (hg x hx).isGLB
      have h2 := glb_shift' (step_lb (adm_ext hx le_rfl) univ
        (fun t ht => hS m (ext x) (adm_ext hx (by omega)) t ht)) h1
      rwa [inter_univ] at h2
    have hbdd : ∀ a' ∈ UC I, BddBelow (ψs I ψ (m + 1) '' (UC I ∩ Ici a')) := by
      intro a' ha'
      obtain ⟨α, hα, hαa⟩ := mem_UC.1 ha'
      set x' : Fin (m + 2) → ℝ := fun j => if j.val = 0 then α else a'
      have hx' : x' ∈ chainDomain I (m + 1) := by
        refine ⟨by simpa [x'] using hα, fun l l' hll' => ?_⟩
        have := Fin.le_def.1 hll'
        simp only [x']
        split_ifs <;> first | exact le_rfl | exact hαa | (exfalso; omega)
      have e : ext x' (m + 1) = a' := by simp [ext, x']
      have := key x' hx'
      rw [e] at this
      exact ⟨_, this.1⟩
    have hψc : ConvexOn ℝ (UC I) (ψs I ψ (m + 1)) := (hc m).add (hK m).2.2.1
    obtain ⟨cu, mu⟩ := upInf_convex hBc hBc hψc
      (fun a ha => ⟨a, show a ∈ UC I ∩ Ici a from ⟨ha, mem_Ici.2 le_rfl⟩⟩) hbdd
    refine ⟨fun i => if i.val < m + 1 then gs I ψ i.val else upInf (UC I) (ψs I ψ (m + 1)),
      0, fun i hi => ?_, convexOn_const 0 hBc, fun _ _ _ _ _ => le_rfl, ?_⟩
    · by_cases h : i.val < m + 1
      · simp only [h, if_true]; exact hGK i
      · simp only [h, if_false]
        rw [proj_eq, show i.val = m + 1 by omega]
        exact ⟨cu, mu⟩
    intro x hx
    have h1 := key x hx
    have hne : (ψs I ψ (m + 1) '' (UC I ∩ Ici (ext x (m + 1)))).Nonempty :=
      ⟨_, ext x (m + 1), ⟨(adm_ext hx le_rfl).mem le_rfl le_rfl, mem_Ici.2 le_rfl⟩, rfl⟩
    have h2 : upInf (UC I) (ψs I ψ (m + 1)) (ext x (m + 1)) =
        g x - ∑ i : Fin (m + 2) with m + 1 < i.val, φ i (x i) - csum I ψ m (ext x) :=
      h1.csInf_eq hne
    rw [dif_neg (lt_irrefl _),
      hcs x (fun j => if j < m + 1 then gs I ψ j else upInf (UC I) (ψs I ψ (m + 1))),
      Finset.sum_range_succ]
    have e3 : ∑ j ∈ Finset.range (m + 1),
        (if j < m + 1 then gs I ψ j else upInf (UC I) (ψs I ψ (m + 1))) (ext x j) =
          csum I ψ m (ext x) :=
      Finset.sum_congr rfl fun j hj => by
        rw [if_pos (Finset.mem_range.1 hj)]
    rw [e3, if_neg (lt_irrefl _), h2]
    ring

end EC7

theorem solution {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {f g : (Fin (n + 1) → ℝ) → ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsAdditiveConvexDecomposition (chainDomain I n) f φ)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    (hg : ∀ x ∈ chainDomain I n, IsLeast (f '' transformSet I k x) (g x)) :
    ∃ (G : Fin (n + 1) → ℝ → ℝ) (H : ℝ → ℝ),
      (∀ i : Fin (n + 1), i.val ≤ k →
        ConvexOn ℝ ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n) (G i) ∧
          MonotoneOn (G i) ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n)) ∧
      ConvexOn ℝ (upperClosure I : Set ℝ) H ∧ AntitoneOn H (upperClosure I : Set ℝ) ∧
      ∀ x ∈ chainDomain I n,
        g x = ∑ i : Fin (n + 1) with i.val ≤ k, G i (x i) +
            (if h : k < n then H (x ⟨k + 1, by omega⟩) else 0) +
          ∑ i : Fin (n + 1) with k < i.val, φ i (x i) :=
  EC7.main hk1 hkn hI hφ hmono hg
