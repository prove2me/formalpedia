-- Prove2me | solution 1 for CvxComposite.Conj.theorem_12_a
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:10:43.316401+00:00
-- url     : https://prove2.me/submissions/9f80bde1-0647-49c1-8527-089254313e95

import Mathlib
import Definitions.hex_37.hex_79.Def_CvxComposite_Conj_Setting
open scoped InnerProductSpace Pointwise

open CvxComposite
open CvxComposite.Conj

open MoreauProx.Characterization MoreauProx.Decomposition

/-- Theorem 12(a), p. 10; Γ₀(E₂) in the printed equality hypothesis is read as Γ₀(E₁). -/
theorem solution {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (K : Set E₂) (hK : IsClosedConvexCone K)
    (D : Set E₁) (hD : D.Nonempty) (F : E₁ → E₂) (hF : IsKConvex K D F)
    (g : E₂ → EReal) (hg : IsProperConvex g) (h7 : Cond7 K D F g) :
    (∀ p : E₁, conj (comp g D F) p ≤ lscHull (eta K D F g) p) ∧
    ((∀ v : E₂, -v ∈ polarCone K → GammaZero (scal v D F)) →
      LowerSemicontinuous g → KIncreasing K g →
      (F '' D ∩ effDom g).Nonempty →
      ∀ p : E₁, conj (comp g D F) p = lscHull (eta K D F g) p) := by
        have GEN1 : ∀ (C : Set (E₁ × ℝ)), Convex ℝ C → IsClosed C →
            (∀ q t t', (q, t) ∈ C → t ≤ t' → (q, t') ∈ C) → ∀ (z : E₁) (r : ℝ), (z, r) ∉ C →
            ((∃ a0 : E₁, ∃ b0 : ℝ, ∀ q t, (q, t) ∈ C → ⟪a0, q⟫_ℝ - b0 ≤ t) ∨ (∃ r' : ℝ, (z, r') ∈ C)) →
            ∃ a : E₁, ∃ b : ℝ, (∀ q t, (q, t) ∈ C → ⟪a, q⟫_ℝ - b ≤ t) ∧ r < ⟪a, z⟫_ℝ - b := by
          intro C hCc hCcl hup z r hz halt
          obtain ⟨f, u, hfz, hfC⟩ := geometric_hahn_banach_point_closed hCc hCcl hz
          set a : E₁ := (InnerProductSpace.toDual ℝ E₁).symm (f.comp (ContinuousLinearMap.inl ℝ E₁ ℝ))
            with ha_def
          set s : ℝ := f ((0 : E₁), (1 : ℝ)) with hs_def
          have hf : ∀ (q : E₁) (t : ℝ), f (q, t) = ⟪a, q⟫_ℝ + s * t := by
            intro q t
            have e : ((q, t) : E₁ × ℝ) = (q, 0) + t • ((0 : E₁), (1 : ℝ)) := by
              ext <;> simp
            rw [e, map_add, map_smul, smul_eq_mul, ha_def, InnerProductSpace.toDual_symm_apply]
            simp [hs_def, mul_comm]
          have hfz' : ⟪a, z⟫_ℝ + s * r < u := by rw [← hf]; exact hfz
          have hfC' : ∀ q t, (q, t) ∈ C → u < ⟪a, q⟫_ℝ + s * t := by
            intro q t h; rw [← hf]; exact hfC _ h
          rcases lt_trichotomy s 0 with hs | hs | hs
          · refine ⟨0, -r - 1, ?_, ?_⟩
            · intro q t hqt
              exfalso
              set X := ⟪a, q⟫_ℝ + s * t - u
              have hs0 : s ≠ 0 := ne_of_lt hs
              have hT : 0 ≤ (|X| + 1) / (-s) := div_nonneg (by positivity) (by linarith)
              have h1 := hfC' q (t + (|X| + 1) / (-s)) (hup q t _ hqt (by linarith))
              have h2 : s * (t + (|X| + 1) / (-s)) = s * t - (|X| + 1) := by
                field_simp; ring
              rw [h2] at h1
              have := le_abs_self X
              linarith
            · simp
          · rw [hs] at hfz' hfC'
            simp only [zero_mul, add_zero] at hfz' hfC'
            rcases halt with ⟨a0, b0, hmin⟩ | ⟨r', hr'⟩
            · set lam := (|r - ⟪a0, z⟫_ℝ + b0| + 1) / (u - ⟪a, z⟫_ℝ)
              have hpos : 0 < u - ⟪a, z⟫_ℝ := by linarith
              have hlam : 0 ≤ lam := div_nonneg (by positivity) hpos.le
              have hlz : lam * (u - ⟪a, z⟫_ℝ) = |r - ⟪a0, z⟫_ℝ + b0| + 1 :=
                div_mul_cancel₀ _ hpos.ne'
              refine ⟨a0 - lam • a, b0 - lam * u, ?_, ?_⟩
              · intro q t hqt
                have h1 := hmin q t hqt
                have h2 := hfC' q t hqt
                rw [inner_sub_left, real_inner_smul_left]
                nlinarith
              · rw [inner_sub_left, real_inner_smul_left]
                have := le_abs_self (r - ⟪a0, z⟫_ℝ + b0)
                nlinarith
            · have := hfC' z r' hr'
              linarith
          · refine ⟨(-s⁻¹) • a, -s⁻¹ * u, ?_, ?_⟩
            · intro q t hqt
              have h1 := hfC' q t hqt
              rw [real_inner_smul_left]
              have : s⁻¹ * (u - ⟪a, q⟫_ℝ) < s⁻¹ * (s * t) :=
                mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hs)
              rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
              linarith
            · rw [real_inner_smul_left]
              have : s⁻¹ * (s * r) < s⁻¹ * (u - ⟪a, z⟫_ℝ) :=
                mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hs)
              rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
              linarith
        have FM1 : ∀ f : E₁ → EReal, EConvex f → LowerSemicontinuous f →
            (∃ x, f x ≠ ⊤ ∧ f x ≠ ⊥) → ∀ (y : E₁) (r : ℝ), (r : EReal) < f y →
            ∃ a : E₁, ∃ b : ℝ, (∀ q, ((⟪a, q⟫_ℝ - b : ℝ) : EReal) ≤ f q) ∧ r < ⟪a, y⟫_ℝ - b := by
          intro f hfc hfl ⟨x1, hx1t, hx1b⟩ y r hr
          set C : Set (E₁ × ℝ) := {p | f p.1 ≤ ((p.2 : ℝ) : EReal)} with hC
          have hCc : Convex ℝ C := hfc
          have hCcl : IsClosed C := by
            have := hfl.isClosed_epigraph
            exact this.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
          have hup : ∀ q t t', (q, t) ∈ C → t ≤ t' → (q, t') ∈ C := by
            intro q t t' h htt
            exact le_trans h (EReal.coe_le_coe_iff.mpr htt)
          have conv : ∀ (a : E₁) (b : ℝ), (∀ q t, (q, t) ∈ C → ⟪a, q⟫_ℝ - b ≤ t) →
              ∀ q, ((⟪a, q⟫_ℝ - b : ℝ) : EReal) ≤ f q := by
            intro a b H q
            by_contra hne
            replace hne := not_le.mp hne
            obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hne
            have := H q t (le_of_lt h1)
            have h2' := EReal.coe_lt_coe_iff.mp h2
            linarith
          set F1 := (f x1).toReal
          have hF1 : f x1 = (F1 : EReal) := (EReal.coe_toReal hx1t hx1b).symm
          have hn1 : (x1, F1 - 1) ∉ C := by
            intro h
            change f x1 ≤ ((F1 - 1 : ℝ) : EReal) at h
            rw [hF1, EReal.coe_le_coe_iff] at h
            linarith
          have hm1 : (x1, F1) ∈ C := by change f x1 ≤ (F1 : EReal); rw [hF1]
          obtain ⟨a1, b1, hab1, -⟩ := GEN1 C hCc hCcl hup x1 (F1 - 1) hn1 (Or.inr ⟨F1, hm1⟩)
          have hny : (y, r) ∉ C := by
            intro h
            change f y ≤ (r : EReal) at h
            exact absurd hr (not_lt.mpr h)
          obtain ⟨a, b, hab, hlt⟩ := GEN1 C hCc hCcl hup y r hny (Or.inl ⟨a1, b1, hab1⟩)
          exact ⟨a, b, conv a b hab, hlt⟩
        have GEN2 : ∀ (C : Set (E₂ × ℝ)), Convex ℝ C → IsClosed C →
            (∀ q t t', (q, t) ∈ C → t ≤ t' → (q, t') ∈ C) → ∀ (z : E₂) (r : ℝ), (z, r) ∉ C →
            ((∃ a0 : E₂, ∃ b0 : ℝ, ∀ q t, (q, t) ∈ C → ⟪a0, q⟫_ℝ - b0 ≤ t) ∨ (∃ r' : ℝ, (z, r') ∈ C)) →
            ∃ a : E₂, ∃ b : ℝ, (∀ q t, (q, t) ∈ C → ⟪a, q⟫_ℝ - b ≤ t) ∧ r < ⟪a, z⟫_ℝ - b := by
          intro C hCc hCcl hup z r hz halt
          obtain ⟨f, u, hfz, hfC⟩ := geometric_hahn_banach_point_closed hCc hCcl hz
          set a : E₂ := (InnerProductSpace.toDual ℝ E₂).symm (f.comp (ContinuousLinearMap.inl ℝ E₂ ℝ))
            with ha_def
          set s : ℝ := f ((0 : E₂), (1 : ℝ)) with hs_def
          have hf : ∀ (q : E₂) (t : ℝ), f (q, t) = ⟪a, q⟫_ℝ + s * t := by
            intro q t
            have e : ((q, t) : E₂ × ℝ) = (q, 0) + t • ((0 : E₂), (1 : ℝ)) := by
              ext <;> simp
            rw [e, map_add, map_smul, smul_eq_mul, ha_def, InnerProductSpace.toDual_symm_apply]
            simp [hs_def, mul_comm]
          have hfz' : ⟪a, z⟫_ℝ + s * r < u := by rw [← hf]; exact hfz
          have hfC' : ∀ q t, (q, t) ∈ C → u < ⟪a, q⟫_ℝ + s * t := by
            intro q t h; rw [← hf]; exact hfC _ h
          rcases lt_trichotomy s 0 with hs | hs | hs
          · refine ⟨0, -r - 1, ?_, ?_⟩
            · intro q t hqt
              exfalso
              set X := ⟪a, q⟫_ℝ + s * t - u
              have hs0 : s ≠ 0 := ne_of_lt hs
              have hT : 0 ≤ (|X| + 1) / (-s) := div_nonneg (by positivity) (by linarith)
              have h1 := hfC' q (t + (|X| + 1) / (-s)) (hup q t _ hqt (by linarith))
              have h2 : s * (t + (|X| + 1) / (-s)) = s * t - (|X| + 1) := by
                field_simp; ring
              rw [h2] at h1
              have := le_abs_self X
              linarith
            · simp
          · rw [hs] at hfz' hfC'
            simp only [zero_mul, add_zero] at hfz' hfC'
            rcases halt with ⟨a0, b0, hmin⟩ | ⟨r', hr'⟩
            · set lam := (|r - ⟪a0, z⟫_ℝ + b0| + 1) / (u - ⟪a, z⟫_ℝ)
              have hpos : 0 < u - ⟪a, z⟫_ℝ := by linarith
              have hlam : 0 ≤ lam := div_nonneg (by positivity) hpos.le
              have hlz : lam * (u - ⟪a, z⟫_ℝ) = |r - ⟪a0, z⟫_ℝ + b0| + 1 :=
                div_mul_cancel₀ _ hpos.ne'
              refine ⟨a0 - lam • a, b0 - lam * u, ?_, ?_⟩
              · intro q t hqt
                have h1 := hmin q t hqt
                have h2 := hfC' q t hqt
                rw [inner_sub_left, real_inner_smul_left]
                nlinarith
              · rw [inner_sub_left, real_inner_smul_left]
                have := le_abs_self (r - ⟪a0, z⟫_ℝ + b0)
                nlinarith
            · have := hfC' z r' hr'
              linarith
          · refine ⟨(-s⁻¹) • a, -s⁻¹ * u, ?_, ?_⟩
            · intro q t hqt
              have h1 := hfC' q t hqt
              rw [real_inner_smul_left]
              have : s⁻¹ * (u - ⟪a, q⟫_ℝ) < s⁻¹ * (s * t) :=
                mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hs)
              rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
              linarith
            · rw [real_inner_smul_left]
              have : s⁻¹ * (s * r) < s⁻¹ * (u - ⟪a, z⟫_ℝ) :=
                mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hs)
              rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
              linarith
        have FM2 : ∀ f : E₂ → EReal, EConvex f → LowerSemicontinuous f →
            (∃ x, f x ≠ ⊤ ∧ f x ≠ ⊥) → ∀ (y : E₂) (r : ℝ), (r : EReal) < f y →
            ∃ a : E₂, ∃ b : ℝ, (∀ q, ((⟪a, q⟫_ℝ - b : ℝ) : EReal) ≤ f q) ∧ r < ⟪a, y⟫_ℝ - b := by
          intro f hfc hfl ⟨x1, hx1t, hx1b⟩ y r hr
          set C : Set (E₂ × ℝ) := {p | f p.1 ≤ ((p.2 : ℝ) : EReal)} with hC
          have hCc : Convex ℝ C := hfc
          have hCcl : IsClosed C := by
            have := hfl.isClosed_epigraph
            exact this.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
          have hup : ∀ q t t', (q, t) ∈ C → t ≤ t' → (q, t') ∈ C := by
            intro q t t' h htt
            exact le_trans h (EReal.coe_le_coe_iff.mpr htt)
          have conv : ∀ (a : E₂) (b : ℝ), (∀ q t, (q, t) ∈ C → ⟪a, q⟫_ℝ - b ≤ t) →
              ∀ q, ((⟪a, q⟫_ℝ - b : ℝ) : EReal) ≤ f q := by
            intro a b H q
            by_contra hne
            replace hne := not_le.mp hne
            obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hne
            have := H q t (le_of_lt h1)
            have h2' := EReal.coe_lt_coe_iff.mp h2
            linarith
          set F1 := (f x1).toReal
          have hF1 : f x1 = (F1 : EReal) := (EReal.coe_toReal hx1t hx1b).symm
          have hn1 : (x1, F1 - 1) ∉ C := by
            intro h
            change f x1 ≤ ((F1 - 1 : ℝ) : EReal) at h
            rw [hF1, EReal.coe_le_coe_iff] at h
            linarith
          have hm1 : (x1, F1) ∈ C := by change f x1 ≤ (F1 : EReal); rw [hF1]
          obtain ⟨a1, b1, hab1, -⟩ := GEN2 C hCc hCcl hup x1 (F1 - 1) hn1 (Or.inr ⟨F1, hm1⟩)
          have hny : (y, r) ∉ C := by
            intro h
            change f y ≤ (r : EReal) at h
            exact absurd hr (not_lt.mpr h)
          obtain ⟨a, b, hab, hlt⟩ := GEN2 C hCc hCcl hup y r hny (Or.inl ⟨a1, b1, hab1⟩)
          exact ⟨a, b, conv a b hab, hlt⟩
        have ER1 : ∀ (c b : ℝ) (e : EReal), ((c - b : ℝ) : EReal) ≤ e → (c : EReal) - e ≤ b := by
          intro c b e h
          induction e using EReal.rec with
          | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
          | top => simp
          | coe t =>
            rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
            rw [EReal.coe_le_coe_iff] at h
            linarith
        have ER2 : ∀ (c1 c2 a b : ℝ) (e : EReal), 0 ≤ a → 0 ≤ b → a + b = 1 →
            (c1 : EReal) ≤ e → (c2 : EReal) ≤ e → ((a * c1 + b * c2 : ℝ) : EReal) ≤ e := by
          intro c1 c2 a b e ha hb hab h1 h2
          induction e using EReal.rec with
          | bot => exact absurd h1 (by simp)
          | top => simp
          | coe t =>
            rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
            have e1 := mul_le_mul_of_nonneg_left h1 ha
            have e2 := mul_le_mul_of_nonneg_left h2 hb
            have e3 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
            linarith
        have scal_in : ∀ v x, x ∈ D → scal v D F x = ((⟪v, F x⟫_ℝ : ℝ) : EReal) := by
          intro v x hx; simp [scal, comp, hx]
        have scal_out : ∀ v x, x ∉ D → scal v D F x = ⊤ := by
          intro v x hx; simp [scal, comp, hx]
        have comp_in : ∀ x, x ∈ D → comp g D F x = g (F x) := by
          intro x hx; simp [comp, hx]
        have comp_out : ∀ x, x ∉ D → comp g D F x = ⊤ := by
          intro x hx; simp [comp, hx]
        -- bound on conj of scal
        have conjscal_le : ∀ (v : E₂) (q : E₁) (β : ℝ), (∀ x ∈ D, ⟪x, q⟫_ℝ - ⟪v, F x⟫_ℝ ≤ β) →
            conj (scal v D F) q ≤ β := by
          intro v q β H
          refine iSup_le fun x => ?_
          by_cases hx : x ∈ D
          · rw [scal_in v x hx]
            exact ER1 _ _ _ (EReal.coe_le_coe_iff.mpr (by linarith [H x hx]))
          · rw [scal_out v x hx]; simp
        have conjg_le : ∀ (v : E₂) (α : ℝ), (∀ y, ((⟪y, v⟫_ℝ - α : ℝ) : EReal) ≤ g y) →
            conj g v ≤ α := by
          intro v α H
          exact iSup_le fun y => ER1 _ _ _ (H y)
        -- Part 1
        have part1 : ∀ p : E₁, conj (comp g D F) p ≤ lscHull (eta K D F g) p := by
          intro p
          refine le_iInf₂ fun α hα => ?_
          obtain ⟨u, hu, hηu⟩ := hα
          refine iSup_le fun x => ?_
          by_cases hx : x ∈ D
          · rw [comp_in x hx]
            induction hgx : g (F x) using EReal.rec with
            | bot => exact absurd hgx (hg.1 _)
            | top => simp
            | coe G =>
              rw [← EReal.coe_sub]
              have hlim : Filter.Tendsto (fun k => ((⟪x, u k⟫_ℝ - G : ℝ) : EReal)) Filter.atTop
                  (nhds ((⟪x, p⟫_ℝ - G : ℝ) : EReal)) := by
                apply (continuous_coe_real_ereal.tendsto _).comp
                exact ((continuous_const.inner continuous_id).tendsto p).comp hu |>.sub_const G
              refine le_of_tendsto_of_tendsto' hlim hηu fun k => ?_
              refine le_iInf₂ fun v _ => ?_
              have h1 : ((⟪F x, v⟫_ℝ - G : ℝ) : EReal) ≤ conj g v := by
                rw [EReal.coe_sub, ← hgx]; exact le_iSup (fun y => ((⟪y, v⟫_ℝ : ℝ) : EReal) - g y) (F x)
              have h2 : ((⟪x, u k⟫_ℝ - ⟪v, F x⟫_ℝ : ℝ) : EReal) ≤ conj (scal v D F) (u k) := by
                rw [EReal.coe_sub, ← scal_in v x hx]
                exact le_iSup (fun y => ((⟪y, u k⟫_ℝ : ℝ) : EReal) - scal v D F y) x
              have h3 := add_le_add h1 h2
              rw [← EReal.coe_add] at h3
              refine le_trans (le_of_eq ?_) h3
              congr 1
              rw [real_inner_comm (F x) v]; ring
          · rw [comp_out x hx]; simp
        refine ⟨part1, ?_⟩
        intro hscal hlsc hinc hne p
        apply le_antisymm (part1 p)
        by_contra hlt
        replace hlt := not_le.mp hlt
        obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
        obtain ⟨y1, hy1t⟩ := hg.2.1
        have hy1b := hg.1 y1
        obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ, g y1 = (G1 : EReal) := ⟨_, (EReal.coe_toReal hy1t hy1b).symm⟩
        have slope : ∀ (a : E₂) (b : ℝ), (∀ y, ((⟪a, y⟫_ℝ - b : ℝ) : EReal) ≤ g y) →
            -a ∈ polarCone K := by
          intro a b H k hk
          rw [inner_neg_right]
          by_contra hc
          replace hc : ⟪k, a⟫_ℝ < 0 := by linarith [not_le.mp hc]
          obtain ⟨X, hX⟩ : ∃ X : ℝ, X = G1 + b - ⟪a, y1⟫_ℝ := ⟨_, rfl⟩
          obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (|X| + 1) / (-⟪k, a⟫_ℝ) := ⟨_, rfl⟩
          have ht : 0 ≤ t := by rw [htdef]; exact div_nonneg (by positivity) (by linarith)
          have hc' : -⟪k, a⟫_ℝ ≠ 0 := by linarith
          have hkt : t * ⟪k, a⟫_ℝ = -(|X| + 1) := by
            calc t * ⟪k, a⟫_ℝ = -(t * -⟪k, a⟫_ℝ) := by ring
              _ = -(|X| + 1) := by rw [htdef, div_mul_cancel₀ _ hc']
          have h1 := H (y1 - t • k)
          have h2 : g (y1 - t • k) ≤ g y1 := hinc _ _ (by rw [sub_sub_cancel]; exact hK.2.2.2 k hk t ht)
          have h3 := le_trans h1 h2
          rw [hG1, EReal.coe_le_coe_iff, inner_sub_right, real_inner_smul_right] at h3
          have e := real_inner_comm a k
          rw [← e] at h3
          have := le_abs_self X
          linarith
        obtain ⟨y0, ⟨x0, hx0D, rfl⟩, hx0g⟩ := hne
        have hx0b := hg.1 (F x0)
        obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, g (F x0) = (G0 : EReal) :=
          ⟨_, (EReal.coe_toReal hx0g hx0b).symm⟩
        set S : Set (E₁ × ℝ) := {pt | ∃ v : E₂, -v ∈ polarCone K ∧ ∃ α β : ℝ, α + β ≤ pt.2 ∧
            (∀ y, ((⟪y, v⟫_ℝ - α : ℝ) : EReal) ≤ g y) ∧
            (∀ x ∈ D, ⟪x, pt.1⟫_ℝ - ⟪v, F x⟫_ℝ ≤ β)} with hS
        have hSη : ∀ q t, (q, t) ∈ S → eta K D F g q ≤ t := by
          rintro q t ⟨v, hv, α, β, hαβ, hgα, hDβ⟩
          calc eta K D F g q ≤ conj g v + conj (scal v D F) q := iInf₂_le v hv
            _ ≤ (α : EReal) + β := add_le_add (conjg_le v α hgα) (conjscal_le v q β hDβ)
            _ ≤ t := by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hαβ
        have hSc : Convex ℝ S := by
          rintro ⟨q1, t1⟩ ⟨v1, hv1, α1, β1, h1, hg1, hD1⟩ ⟨q2, t2⟩ ⟨v2, hv2, α2, β2, h2, hg2, hD2⟩
            θ1 θ2 hθ1 hθ2 hθ
          refine ⟨θ1 • v1 + θ2 • v2, ?_, θ1 * α1 + θ2 * α2, θ1 * β1 + θ2 * β2, ?_, ?_, ?_⟩
          · intro k hk
            have e1 := mul_le_mul_of_nonneg_left (hv1 k hk) hθ1
            have e2 := mul_le_mul_of_nonneg_left (hv2 k hk) hθ2
            rw [neg_add, ← smul_neg, ← smul_neg, inner_add_right, real_inner_smul_right,
              real_inner_smul_right]
            linarith
          · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            have e1 := mul_le_mul_of_nonneg_left h1 hθ1
            have e2 := mul_le_mul_of_nonneg_left h2 hθ2
            simp only at e1 e2
            linarith
          · intro y
            have e : ⟪y, θ1 • v1 + θ2 • v2⟫_ℝ - (θ1 * α1 + θ2 * α2) =
                θ1 * (⟪y, v1⟫_ℝ - α1) + θ2 * (⟪y, v2⟫_ℝ - α2) := by
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
            rw [e]; exact ER2 _ _ _ _ _ hθ1 hθ2 hθ (hg1 y) (hg2 y)
          · intro x hx
            have e1 := mul_le_mul_of_nonneg_left (hD1 x hx) hθ1
            have e2 := mul_le_mul_of_nonneg_left (hD2 x hx) hθ2
            simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            simp only at e1 e2
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_left,
              real_inner_smul_left, real_inner_smul_left]
            linarith
        have hSup : ∀ q t t', (q, t) ∈ S → t ≤ t' → (q, t') ∈ S := by
          rintro q t t' ⟨v, hv, α, β, h, hgα, hDβ⟩ htt
          exact ⟨v, hv, α, β, le_trans h htt, hgα, hDβ⟩
        have hCup : ∀ q t t', (q, t) ∈ closure S → t ≤ t' → (q, t') ∈ closure S := by
          intro q t t' h htt
          have hcont : Continuous (fun pt : E₁ × ℝ => pt + ((0 : E₁), t' - t)) :=
            continuous_id.add continuous_const
          have hmaps : Set.MapsTo (fun pt : E₁ × ℝ => pt + ((0 : E₁), t' - t)) S S := by
            rintro ⟨q', s'⟩ hpt
            have := hSup q' s' (s' + (t' - t)) hpt (by linarith)
            simpa using this
          have := map_mem_closure hcont h hmaps
          simpa using this
        have hCmin : ∀ q t, (q, t) ∈ closure S → ⟪x0, q⟫_ℝ - G0 ≤ t := by
          have hsub : S ⊆ {pt : E₁ × ℝ | ⟪x0, pt.1⟫_ℝ - G0 ≤ pt.2} := by
            rintro ⟨q, t⟩ ⟨v, hv, α, β, h, hgα, hDβ⟩
            have e1 := hDβ x0 hx0D
            have e2 := hgα (F x0)
            rw [hG0, EReal.coe_le_coe_iff] at e2
            show ⟪x0, q⟫_ℝ - G0 ≤ t
            have e := real_inner_comm v (F x0)
            dsimp only at h e1
            linarith
          have hcl : IsClosed {pt : E₁ × ℝ | ⟪x0, pt.1⟫_ℝ - G0 ≤ pt.2} :=
            isClosed_le (by fun_prop) (by fun_prop)
          intro q t h
          exact closure_minimal hsub hcl h
        have hpC : (p, r) ∉ closure S := by
          intro h
          obtain ⟨seq, hseqS, hseqlim⟩ := mem_closure_iff_seq_limit.mp h
          obtain ⟨α, -, φ, hφ, hαlim⟩ := (isCompact_univ : IsCompact (Set.univ : Set EReal)).tendsto_subseq
            (x := fun k => eta K D F g (seq k).1) (fun _ => Set.mem_univ _)
          have hq : Filter.Tendsto (fun k => (seq (φ k)).1) Filter.atTop (nhds p) :=
            ((continuous_fst.tendsto _).comp hseqlim).comp hφ.tendsto_atTop
          have ht : Filter.Tendsto (fun k => (((seq (φ k)).2 : ℝ) : EReal)) Filter.atTop
              (nhds (r : EReal)) :=
            (continuous_coe_real_ereal.tendsto _).comp
              (((continuous_snd.tendsto _).comp hseqlim).comp hφ.tendsto_atTop)
          have hαr : α ≤ r := le_of_tendsto_of_tendsto' hαlim ht (fun k => hSη _ _ (hseqS (φ k)))
          have hl : lscHull (eta K D F g) p ≤ α := iInf₂_le α ⟨fun k => (seq (φ k)).1, hq, hαlim⟩
          exact absurd (lt_of_le_of_lt (hl.trans hαr) hr2) (lt_irrefl _)
        obtain ⟨a, b, habC, hrab⟩ :=
          GEN1 (closure S) hSc.closure isClosed_closure hCup p r hpC (Or.inl ⟨x0, G0, hCmin⟩)
        have habS : ∀ q t, (q, t) ∈ S → ⟪a, q⟫_ℝ - b ≤ t := fun q t h => habC q t (subset_closure h)
        obtain ⟨a1, b1, hab1, -⟩ := FM2 g hg.2.2 hlsc ⟨y1, hy1t, hy1b⟩ y1 (G1 - 1)
          (by rw [hG1, EReal.coe_lt_coe_iff]; linarith)
        have hgmin1 : ∀ y, ((⟪y, a1⟫_ℝ - b1 : ℝ) : EReal) ≤ g y := fun y => by
          rw [real_inner_comm]; exact hab1 y
        have haD : a ∈ D := by
          by_contra haD
          obtain ⟨hb, ⟨xx, hxx⟩, hcv, hls⟩ := hscal a1 (slope a1 b1 hab1)
          obtain ⟨a2, b2, hab2, hlt2⟩ := FM1 (scal a1 D F) hcv hls ⟨xx, hxx, hb xx⟩ a (b + b1 + 1)
            (by rw [scal_out a1 a haD]; exact EReal.coe_lt_top _)
          have hmem : (a2, b1 + b2) ∈ S := ⟨a1, slope a1 b1 hab1, b1, b2, le_refl _, hgmin1,
            fun x hx => by
              have := hab2 x
              rw [scal_in a1 x hx, EReal.coe_le_coe_iff] at this
              show ⟪x, a2⟫_ℝ - _ ≤ _
              have e := real_inner_comm x a2
              linarith⟩
          have := habS _ _ hmem
          have e := real_inner_comm a a2
          linarith
        have hga : g (F a) ≤ b := by
          by_contra hgb
          replace hgb := not_le.mp hgb
          obtain ⟨a3, b3, hab3, hlt3⟩ := FM2 g hg.2.2 hlsc ⟨y1, hy1t, hy1b⟩ (F a) b hgb
          have hK3 := slope a3 b3 hab3
          obtain ⟨hb, ⟨xx, hxx⟩, hcv, hls⟩ := hscal a3 hK3
          obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (⟪a3, F a⟫_ℝ - b3 - b) / 2 := ⟨_, rfl⟩
          obtain ⟨a4, b4, hab4, hlt4⟩ := FM1 (scal a3 D F) hcv hls ⟨xx, hxx, hb xx⟩ a
            (⟪a3, F a⟫_ℝ - ε) (by rw [scal_in a3 a haD, EReal.coe_lt_coe_iff]; linarith)
          have hmem : (a4, b3 + b4) ∈ S := ⟨a3, hK3, b3, b4, le_refl _,
            fun y => by rw [real_inner_comm]; exact hab3 y,
            fun x hx => by
              have := hab4 x
              rw [scal_in a3 x hx, EReal.coe_le_coe_iff] at this
              show ⟪x, a4⟫_ℝ - _ ≤ _
              have e := real_inner_comm x a4
              linarith⟩
          have := habS _ _ hmem
          have e := real_inner_comm a a4
          linarith
        have hfin : ((⟪a, p⟫_ℝ - b : ℝ) : EReal) ≤ conj (comp g D F) p := by
          have h1 : ((⟪a, p⟫_ℝ : ℝ) : EReal) - comp g D F a ≤ conj (comp g D F) p :=
            le_iSup (fun x => ((⟪x, p⟫_ℝ : ℝ) : EReal) - comp g D F x) a
          refine le_trans ?_ h1
          rw [comp_in a haD, EReal.coe_sub]
          exact EReal.sub_le_sub le_rfl hga
        have := lt_of_le_of_lt hfin hr1
        rw [EReal.coe_lt_coe_iff] at this
        linarith
