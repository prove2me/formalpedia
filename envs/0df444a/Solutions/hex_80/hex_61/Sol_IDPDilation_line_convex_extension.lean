-- Prove2me | solution 1 for IDPDilation.line_convex_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.774314+00:00
-- url     : https://prove2.me/submissions/e140d989-7143-437c-a874-2856f73af19e

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

/-- A half-space bounded by a hyperplane, together with part of the hyperplane, is convex. -/
lemma lce_convex_side {m : ℕ} (σ : (Fin m → ℝ) → ℝ)
    (hσ : ∀ p q : Fin m → ℝ, ∀ α β : ℝ, α + β = 1 → σ (α • p + β • q) = α * σ p + β * σ q)
    (b : EReal) :
    Convex ℝ {q : (Fin m → ℝ) × ℝ | 0 < σ q.1 ∨ (σ q.1 = 0 ∧ b ≤ (q.2 : EReal))} := by
  intro p hp q hq α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  rw [hσ _ _ _ _ hαβ]
  rcases hα.eq_or_lt with h0 | hpos
  · subst h0
    have hb1 : β = 1 := by linarith
    subst hb1
    simpa using hq
  rcases hβ.eq_or_lt with h0' | hposb
  · subst h0'
    have ha1 : α = 1 := by linarith
    subst ha1
    simpa using hp
  rcases hp with hp | ⟨hp0, hpb⟩
  · left
    rcases hq with hq | ⟨hq0, _⟩
    · nlinarith [mul_pos hpos hp, mul_pos hposb hq]
    · rw [hq0]; nlinarith [mul_pos hpos hp]
  · rcases hq with hq | ⟨hq0, hqb⟩
    · left; rw [hp0]; nlinarith [mul_pos hposb hq]
    · right
      refine ⟨by rw [hp0, hq0]; ring, ?_⟩
      rcases le_total p.2 q.2 with hle | hle
      · refine hpb.trans (EReal.coe_le_coe_iff.mpr ?_)
        have := mul_le_mul_of_nonneg_left hle hβ
        have e : p.2 = (α + β) * p.2 := by rw [hαβ, one_mul]
        linarith
      · refine hqb.trans (EReal.coe_le_coe_iff.mpr ?_)
        have := mul_le_mul_of_nonneg_left hle hα
        have e : q.2 = (α + β) * q.2 := by rw [hαβ, one_mul]
        linarith

/-- The key Jensen-type fact: points of the convex hull of the lattice epigraph above a lattice
point `z` of the line lie above `h z`. -/
lemma lce_key {m : ℕ} (h : (Fin m → ℤ) → EReal)
    (L : AffineSubspace ℝ (Fin m → ℝ)) (hL : Module.finrank ℝ L.direction = 1)
    (h3 : ∀ zA zB z : Fin m → ℤ, castVec zA ∈ L → castVec zB ∈ L → castVec z ∈ L →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → castVec z = α • castVec zA + (1 - α) • castVec zB →
      ∀ tA tB : ℝ, h zA ≤ (tA : EReal) → h zB ≤ (tB : EReal) →
        h z ≤ ((α * tA + (1 - α) * tB : ℝ) : EReal))
    (z : Fin m → ℤ) (hz : castVec z ∈ L) (t : ℝ)
    (ht : (castVec z, t) ∈ convexHull ℝ {q : (Fin m → ℝ) × ℝ |
      ∃ z', castVec z' ∈ L ∧ q.1 = castVec z' ∧ h z' ≤ (q.2 : EReal)}) :
    h z ≤ (t : EReal) := by
  set P := {q : (Fin m → ℝ) × ℝ |
      ∃ z', castVec z' ∈ L ∧ q.1 = castVec z' ∧ h z' ≤ (q.2 : EReal)} with hPdef
  rcases eq_or_ne (h z) ⊥ with hbot | hnbot
  · rw [hbot]; exact bot_le
  -- parametrize the line
  obtain ⟨v, hv0, hvspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := L.direction)).mp hL
  set w : Fin m → ℝ := (v : Fin m → ℝ) with hwdef
  have hw0 : w ≠ 0 := by
    intro hw; apply hv0; ext1; simpa [hwdef] using hw
  have hww : w ⬝ᵥ w ≠ 0 := fun h0 => hw0 (dotProduct_self_eq_zero.mp h0)
  set x0 : Fin m → ℝ := castVec z with hx0
  let s : (Fin m → ℝ) → ℝ := fun x => ((x - x0) ⬝ᵥ w) / (w ⬝ᵥ w)
  have hpar : ∀ x ∈ L, x = x0 + s x • w := by
    intro x hx
    obtain ⟨c, hc⟩ := hvspan ⟨x - x0, AffineSubspace.vsub_mem_direction hx hz⟩
    have hc' : c • w = x - x0 := by
      have := congrArg Subtype.val hc; simpa [hwdef] using this
    have hs : s x = c := by
      simp only [s]; rw [← hc', smul_dotProduct, smul_eq_mul, mul_div_assoc,
        div_self hww, mul_one]
    rw [hs, hc']; abel
  have hs0 : s x0 = 0 := by simp [s]
  have hcomb : ∀ p q : Fin m → ℝ, ∀ α β : ℝ, α + β = 1 →
      s (α • p + β • q) = α * s p + β * s q := by
    intro p q α β hab
    simp only [s]
    have e : α • p + β • q - x0 = α • (p - x0) + β • (q - x0) := by
      rw [smul_sub, smul_sub, show α • p + β • q - x0 = α • p + β • q - (α + β) • x0 by
        rw [hab, one_smul], add_smul]; abel
    rw [e, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hmid : ∀ q ∈ P, s q.1 = 0 → h z ≤ (q.2 : EReal) := by
    rintro q ⟨z', hz'L, hq1, hq2⟩ hs
    have e : castVec z' = x0 := by
      have := hpar _ hz'L; rw [← hq1, hs, zero_smul, add_zero] at this; rw [← hq1]; exact this
    have : z' = z := by
      funext i; have := congrFun e i; simp only [hx0, castVec] at this; exact_mod_cast this
    rw [← this]; exact hq2
  -- a convex superset of P suffices
  suffices hH : ∃ H : Set ((Fin m → ℝ) × ℝ), P ⊆ H ∧ Convex ℝ H ∧
      ((x0, t) ∈ H → h z ≤ (t : EReal)) by
    obtain ⟨H, hPH, hHc, hHt⟩ := hH
    exact hHt (convexHull_min hPH hHc ht)
  by_cases hLft : ∃ q ∈ P, s q.1 < 0
  · by_cases hRgt : ∃ q ∈ P, 0 < s q.1
    · -- points on both sides: a supporting line
      obtain ⟨qA, ⟨zA, hzAL, hqA1, hqA2⟩, hsA⟩ := hLft
      obtain ⟨qB, ⟨zB, hzBL, hqB1, hqB2⟩, hsB⟩ := hRgt
      -- three point inequality in slope form
      have hslope : ∀ qA ∈ P, s qA.1 < 0 → ∀ qB ∈ P, 0 < s qB.1 →
          ∃ a : ℝ, h z = a ∧ a * (s qB.1 - s qA.1) ≤ s qB.1 * qA.2 - s qA.1 * qB.2 := by
        rintro qA ⟨zA, hzAL, hqA1, hqA2⟩ hsA qB ⟨zB, hzBL, hqB1, hqB2⟩ hsB
        set sA := s qA.1; set sB := s qB.1
        have hD : 0 < sB - sA := by linarith
        set α := sB / (sB - sA) with hαdef
        have hα0 : 0 ≤ α := div_nonneg hsB.le hD.le
        have hα1 : α ≤ 1 := by rw [hαdef, div_le_one hD]; linarith
        have hpt : castVec z = α • castVec zA + (1 - α) • castVec zB := by
          have eA := hpar _ hzAL; have eB := hpar _ hzBL
          rw [← hqA1] at eA ⊢; rw [← hqB1] at eB ⊢
          rw [eA, eB]
          have hz0 : α * sA + (1 - α) * sB = 0 := by
            rw [hαdef]; field_simp; ring
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (-(w i)) * hz0
        have key := h3 zA zB z hzAL hzBL hz α hα0 hα1 hpt qA.2 qB.2
          hqA2 hqB2
        have hnt : h z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) key
        refine ⟨(h z).toReal, (EReal.coe_toReal hnt hnbot).symm, ?_⟩
        rw [← EReal.coe_toReal hnt hnbot, EReal.coe_le_coe_iff] at key
        have e : α * qA.2 + (1 - α) * qB.2 = (sB * qA.2 - sA * qB.2) / (sB - sA) := by
          rw [hαdef]; field_simp; ring
        rw [e, le_div_iff₀ hD] at key
        exact key
      obtain ⟨a, ha, -⟩ := hslope qA ⟨zA, hzAL, hqA1, hqA2⟩ hsA qB ⟨zB, hzBL, hqB1, hqB2⟩ hsB
      have hsl : ∀ qA ∈ P, s qA.1 < 0 → ∀ qB ∈ P, 0 < s qB.1 →
          (a - qA.2) / (-s qA.1) ≤ (qB.2 - a) / s qB.1 := by
        intro qA hqA hsA qB hqB hsB
        obtain ⟨a', ha', hk⟩ := hslope qA hqA hsA qB hqB hsB
        rw [ha] at ha'; have : a' = a := (EReal.coe_injective ha').symm
        subst this
        rw [div_le_div_iff₀ (by linarith) hsB]; nlinarith
      let SL : Set ℝ := {σ | ∃ q ∈ P, s q.1 < 0 ∧ σ = (a - q.2) / (-s q.1)}
      have hSLne : SL.Nonempty := ⟨_, qA, ⟨zA, hzAL, hqA1, hqA2⟩, hsA, rfl⟩
      have hSLbdd : BddAbove SL := by
        refine ⟨(qB.2 - a) / s qB.1, ?_⟩
        rintro σ ⟨q, hq, hsq, rfl⟩
        exact hsl q hq hsq qB ⟨zB, hzBL, hqB1, hqB2⟩ hsB
      set c := sSup SL
      refine ⟨{q | a + c * s q.1 ≤ q.2}, ?_, ?_, ?_⟩
      · intro q hq
        simp only [Set.mem_ofPred_eq]
        rcases lt_trichotomy (s q.1) 0 with hneg | hzero | hposq
        · have hle : (a - q.2) / (-s q.1) ≤ c := le_csSup hSLbdd ⟨q, hq, hneg, rfl⟩
          rw [div_le_iff₀ (by linarith)] at hle; nlinarith
        · have := hmid q hq hzero
          rw [ha, EReal.coe_le_coe_iff] at this
          rw [hzero]; linarith
        · have hle : c ≤ (q.2 - a) / s q.1 := by
            apply csSup_le hSLne
            rintro σ ⟨q', hq', hsq', rfl⟩
            exact hsl q' hq' hsq' q hq hposq
          rw [le_div_iff₀ hposq] at hle; linarith
      · intro p hp q hq α β hα hβ hαβ
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
          Prod.smul_snd, smul_eq_mul] at hp hq ⊢
        rw [hcomb _ _ _ _ hαβ]
        have h1 := mul_le_mul_of_nonneg_left hp hα
        have h2 := mul_le_mul_of_nonneg_left hq hβ
        have : a = (α + β) * a := by rw [hαβ, one_mul]
        nlinarith
      · intro hH
        simp only [Set.mem_ofPred_eq, hs0, mul_zero, add_zero] at hH
        rw [ha]; exact EReal.coe_le_coe_iff.mpr hH
    · -- no points to the right
      push Not at hRgt
      refine ⟨{q | 0 < (fun x => -s x) q.1 ∨ ((fun x => -s x) q.1 = 0 ∧ h z ≤ (q.2 : EReal))},
        ?_, lce_convex_side (fun x => -s x) (fun p q α β hab => by
          show -s (α • p + β • q) = α * -s p + β * -s q
          rw [hcomb p q α β hab]; ring) (h z), ?_⟩
      · intro q hq
        simp only [Set.mem_ofPred_eq]
        rcases (hRgt q hq).lt_or_eq with hlt | heq
        · left; linarith
        · right; exact ⟨by rw [heq]; simp, hmid q hq heq⟩
      · intro hH
        simp only [Set.mem_ofPred_eq, hs0, neg_zero, lt_irrefl, false_or] at hH
        exact hH.2
  · -- no points to the left
    push Not at hLft
    refine ⟨{q | 0 < s q.1 ∨ (s q.1 = 0 ∧ h z ≤ (q.2 : EReal))}, ?_,
      lce_convex_side s hcomb _, ?_⟩
    · intro q hq
      simp only [Set.mem_ofPred_eq]
      rcases (hLft q hq).lt_or_eq with hlt | heq
      · left; exact hlt
      · right; exact ⟨heq.symm, hmid q hq heq.symm⟩
    · intro hH
      simp only [Set.mem_ofPred_eq, hs0, lt_irrefl, false_or] at hH
      exact hH.2

theorem solution {m : ℕ} (h : (Fin m → ℤ) → EReal)
    (L : AffineSubspace ℝ (Fin m → ℝ)) (hL : Module.finrank ℝ L.direction = 1)
    (h3 : ∀ zA zB z : Fin m → ℤ, castVec zA ∈ L → castVec zB ∈ L → castVec z ∈ L →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → castVec z = α • castVec zA + (1 - α) • castVec zB →
      ∀ tA tB : ℝ, h zA ≤ (tA : EReal) → h zB ≤ (tB : EReal) →
        h z ≤ ((α * tA + (1 - α) * tB : ℝ) : EReal)) :
    ConvexExtensibleOnExt h {z | castVec z ∈ L} := by
  set P := {q : (Fin m → ℝ) × ℝ |
      ∃ z', castVec z' ∈ L ∧ q.1 = castVec z' ∧ h z' ≤ (q.2 : EReal)} with hPdef
  set E := convexHull ℝ P with hEdef
  let F : (Fin m → ℝ) → EReal := fun x => sInf {v : EReal | ∃ t : ℝ, (x, t) ∈ E ∧ v = t}
  have hFle : ∀ x (y : ℝ), F x ≤ (y : EReal) ↔ ∀ ε > (0 : ℝ), ∃ t : ℝ, t ≤ y + ε ∧ (x, t) ∈ E := by
    intro x y
    constructor
    · intro hF ε hε
      have : F x < ((y + ε : ℝ) : EReal) := lt_of_le_of_lt hF (EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨v, ⟨t, htE, rfl⟩, hvt⟩ := sInf_lt_iff.mp this
      exact ⟨t, (EReal.coe_lt_coe_iff.mp hvt).le, htE⟩
    · intro hall
      apply le_of_forall_gt_imp_ge_of_dense
      intro c hc
      obtain ⟨r, hyr, hrc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
      have hyr' : y < r := EReal.coe_lt_coe_iff.mp hyr
      obtain ⟨t, htle, htE⟩ := hall (r - y) (by linarith)
      refine le_trans ?_ hrc.le
      refine le_trans (sInf_le ⟨t, htE, rfl⟩) ?_
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine ⟨F, ?_, ?_⟩
  · have hset : {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} =
        {q | ∀ ε > (0 : ℝ), ∃ t : ℝ, t ≤ q.2 + ε ∧ (q.1, t) ∈ E} := by
      ext q; exact hFle q.1 q.2
    rw [hset]
    intro p hp q hq α β hα hβ hαβ ε hε
    obtain ⟨t1, ht1, hE1⟩ := hp ε hε
    obtain ⟨t2, ht2, hE2⟩ := hq ε hε
    refine ⟨α * t1 + β * t2, ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left ht1 hα
      have h2 := mul_le_mul_of_nonneg_left ht2 hβ
      have : ε = (α + β) * ε := by rw [hαβ, one_mul]
      nlinarith
    · have := (convex_convexHull ℝ P) hE1 hE2 hα hβ hαβ
      simpa using this
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    apply le_antisymm
    · apply le_of_forall_gt_imp_ge_of_dense
      intro c hc
      obtain ⟨r, hzr, hrc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
      refine le_trans ?_ hrc.le
      exact sInf_le ⟨r, subset_convexHull ℝ P ⟨z, hz, rfl, hzr.le⟩, rfl⟩
    · apply le_sInf
      rintro v ⟨t, htE, rfl⟩
      exact lce_key h L hL h3 z hz t htE
