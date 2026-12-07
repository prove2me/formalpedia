-- Prove2me | solution 1 for CvxComposite.Conj.theorem_12_b
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:11:21.766629+00:00
-- url     : https://prove2.me/submissions/5f52da1c-2907-48c2-a77b-1d3171ecb3d7

import Mathlib
import Definitions.hex_37.hex_79.Def_CvxComposite_Conj_Setting
open scoped InnerProductSpace Pointwise

open CvxComposite
open CvxComposite.Conj

open MoreauProx.Characterization MoreauProx.Decomposition

/-- Theorem 12(b), p. 10: the qualified dual value is in Γ₀ and its infimum is attained. -/
theorem solution {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (K : Set E₂) (hK : IsClosedConvexCone K)
    (D : Set E₁) (hD : D.Nonempty) (F : E₁ → E₂) (hF : IsKConvex K D F)
    (g : E₂ → EReal) (hg : IsProperConvex g) (h7 : Cond7 K D F g)
    (h10 : (F '' intrinsicInterior ℝ D ∩ intrinsicInterior ℝ (effDom g - K)).Nonempty) :
    GammaZero (eta K D F g) ∧
      ∀ p : E₁, ∃ v : E₂, -v ∈ polarCone K ∧
        eta K D F g p = conj g v + conj (scal v D F) p := by
          have lemRi1 :
              ∀ (D : Set E₁) (x0 : E₁), x0 ∈ intrinsicInterior ℝ D →
                ∃ ε > 0, ∀ p ∈ affineSpan ℝ D, dist p x0 < ε → p ∈ D := by
            intro D x0 hx0
            rw [mem_intrinsicInterior] at hx0
            obtain ⟨y, hy, rfl⟩ := hx0
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
            obtain ⟨ε, hε, hball⟩ := hy
            refine ⟨ε, hε, fun p hp hd => ?_⟩
            have : (⟨p, hp⟩ : affineSpan ℝ D) ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, Subtype.dist_eq]; exact hd
            exact hball this
          have lemRi2 :
              ∀ (D : Set E₂) (x0 : E₂), x0 ∈ intrinsicInterior ℝ D →
                ∃ ε > 0, ∀ p ∈ affineSpan ℝ D, dist p x0 < ε → p ∈ D := by
            intro D x0 hx0
            rw [mem_intrinsicInterior] at hx0
            obtain ⟨y, hy, rfl⟩ := hx0
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
            obtain ⟨ε, hε, hball⟩ := hy
            refine ⟨ε, hε, fun p hp hd => ?_⟩
            have : (⟨p, hp⟩ : affineSpan ℝ D) ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, Subtype.dist_eq]; exact hd
            exact hball this
          have lemRi12 :
              ∀ (D : Set (E₁ × E₂)) (x0 : (E₁ × E₂)), x0 ∈ intrinsicInterior ℝ D →
                ∃ ε > 0, ∀ p ∈ affineSpan ℝ D, dist p x0 < ε → p ∈ D := by
            intro D x0 hx0
            rw [mem_intrinsicInterior] at hx0
            obtain ⟨y, hy, rfl⟩ := hx0
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
            obtain ⟨ε, hε, hball⟩ := hy
            refine ⟨ε, hε, fun p hp hd => ?_⟩
            have : (⟨p, hp⟩ : affineSpan ℝ D) ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, Subtype.dist_eq]; exact hd
            exact hball this
          have lemSeg12 :
              ∀ (S : Set (E₁ × E₂)), Convex ℝ S → ∀ (P Q : (E₁ × E₂)), P ∈ S → ∀ r : ℝ,
                (∀ w ∈ affineSpan ℝ S, dist w Q < r → w ∈ S) → Q ∈ affineSpan ℝ S →
                ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
                (P + μ • (Q - P)) ∈ affineSpan ℝ S ∧
                ∀ w ∈ affineSpan ℝ S, dist w (P + μ • (Q - P)) < μ * r → w ∈ S := by
            intro S hS P Q hP r hQ hQa μ hμ0 hμ1
            have hPa : P ∈ affineSpan ℝ S := subset_affineSpan ℝ S hP
            refine ⟨?_, ?_⟩
            · have := AffineMap.lineMap_mem (k := ℝ) μ hPa hQa
              rwa [AffineMap.lineMap_apply_module', add_comm] at this
            intro w hw hd
            set w' := P + μ⁻¹ • (w - P) with hw'def
            have hw' : w' ∈ affineSpan ℝ S := by
              have := AffineMap.lineMap_mem (k := ℝ) μ⁻¹ hPa hw
              rwa [AffineMap.lineMap_apply_module', add_comm] at this
            have hd' : dist w' Q < r := by
              have e : w' - Q = μ⁻¹ • (w - (P + μ • (Q - P))) := by
                rw [hw'def, smul_sub μ⁻¹ w (P + μ • (Q - P)), smul_add, smul_smul,
                  inv_mul_cancel₀ hμ0.ne', one_smul]
                module
              rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ0.le)]
              rw [dist_eq_norm] at hd
              rw [inv_mul_lt_iff₀ hμ0]; linarith
            have := hQ w' hw' hd'
            have heq : w = (1 - μ) • P + μ • w' := by
              rw [hw'def, smul_add, smul_smul, mul_inv_cancel₀ hμ0.ne', one_smul]
              module
            rw [heq]; exact hS hP this (by linarith) hμ0.le (by ring)
          have lemA0_2 : ∀ (V : Type u_2) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
                (C : Set V) (φ : V → ℝ), (0 : V) ∈ interior C → ConvexOn ℝ C φ →
                ∃ w : V, ∀ z ∈ C, φ 0 + ⟪z, w⟫_ℝ ≤ φ z := by
            intro V _ _ _ C φ h0 hφ'
            have hcont : ContinuousOn (φ) (interior C) := hφ'.continuousOn_interior
            set S : Set (V × ℝ) := {p | p.1 ∈ interior C ∧ (φ) p.1 < p.2} with hS
            have hSopen : IsOpen S := by
              have := ContinuousOn.isOpen_inter_preimage (f := fun p : V × ℝ => p.2 - (φ) p.1)
                (s := interior C ×ˢ Set.univ) (t := Set.Ioi 0)
                (continuous_snd.continuousOn.sub (hcont.comp continuous_fst.continuousOn
                  (fun p hp => hp.1))) (isOpen_interior.prod isOpen_univ) isOpen_Ioi
              have e : S = interior C ×ˢ Set.univ ∩
                  (fun p : V × ℝ => p.2 - (φ) p.1) ⁻¹' Set.Ioi 0 :=
                Set.ext fun p => ⟨fun h => ⟨⟨h.1, trivial⟩, sub_pos.2 h.2⟩, fun h => ⟨h.1.1, sub_pos.1 h.2⟩⟩
              rw [e]; exact this
            have hSconv : Convex ℝ S := by
              intro p hp q hq a b ha hb hab
              refine ⟨hφ'.1.interior hp.1 hq.1 ha hb hab, ?_⟩
              have h1 := hφ'.2 (interior_subset hp.1) (interior_subset hq.1) ha hb hab
              have hp2 := hp.2
              have hq2 := hq.2
              show (φ) (a • p.1 + b • q.1) < a * p.2 + b * q.2
              rw [smul_eq_mul, smul_eq_mul] at h1
              rcases ha.eq_or_lt with ha0 | ha0
              · subst ha0
                have hb1 : b = 1 := by linarith
                subst hb1
                simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul]; exact hq2
              · have k1 := mul_lt_mul_of_pos_left hp2 ha0
                have k2 := mul_le_mul_of_nonneg_left hq2.le hb
                linarith
            have hnot : ((0 : V), φ 0) ∉ S := by
              rintro ⟨_, h⟩; exact lt_irrefl _ h
            obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hnot
            have hfe : ∀ (z : V) (r : ℝ), f (z, r) = f (z, 0) + r * f (0, 1) := by
              intro z r
              have : ((z, r) : V × ℝ) = (z, 0) + r • ((0 : V), (1 : ℝ)) :=
                Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero])
                  (by rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add])
              rw [this, map_add, map_smul, smul_eq_mul]
            set s := f (0, 1)
            have hf0 : f ((0 : V), (0 : ℝ)) = 0 := by
              have : ((0 : V), (0 : ℝ)) = 0 := rfl
              rw [this, map_zero]
            have hs : s < 0 := by
              have := hf ((0 : V), φ 0 + 1) ⟨h0, lt_add_one (φ 0)⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              linarith
            have hint : ∀ z ∈ interior C, φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              by_contra hlt
              push_neg at hlt
              have := hf (z, φ 0 + f (z, 0) / (-s)) ⟨hz, hlt⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              have e : f (z, 0) / (-s) * s = - f (z, 0) := by
                rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hs.ne, mul_one]
              rw [add_mul, e] at this
              linarith
            have hall : ∀ z ∈ C, φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              have hmem : (1/2 : ℝ) • z ∈ interior C := by
                apply hφ'.1.openSegment_interior_self_subset_interior h0 hz
                exact ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by rw [smul_zero, zero_add]⟩
              have h1 := hint _ hmem
              have h2 := hφ'.2 (interior_subset h0) hz (show (0:ℝ) ≤ 1/2 by norm_num)
                (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
              rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at h2
              have h3 : f ((1/2 : ℝ) • z, 0) = (1/2) * f (z, 0) := by
                have : (((1/2 : ℝ) • z, (0:ℝ)) : V × ℝ) = (1/2 : ℝ) • (z, 0) :=
                  Prod.ext rfl (by rw [Prod.smul_snd, smul_zero])
                rw [this, map_smul, smul_eq_mul]
              rw [h3, mul_div_assoc] at h1
              linarith
            set ℓ : V →L[ℝ] ℝ := (-s)⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ V ℝ))
            refine ⟨(InnerProductSpace.toDual ℝ V).symm ℓ, fun z hz => ?_⟩
            have := hall z hz
            have hin : ⟪z, (InnerProductSpace.toDual ℝ V).symm ℓ⟫_ℝ = f (z, 0) / (-s) := by
              rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul, div_eq_inv_mul]
            rw [hin]; exact this
          have lemA2 : ∀ (L : Submodule ℝ E₂) (C : Set E₂) (φ : E₂ → ℝ), C ⊆ L →
                (∃ ε > 0, ∀ z ∈ L, ‖z‖ < ε → z ∈ C) → ConvexOn ℝ C φ →
                ∃ w : E₂, ∀ z ∈ C, φ 0 + ⟪z, w⟫_ℝ ≤ φ z := by
            intro L C φ hCL hball hφ
            obtain ⟨ε, hε, hb⟩ := hball
            have hφ' : ConvexOn ℝ (L.subtype ⁻¹' C) (φ ∘ L.subtype) := hφ.comp_linearMap L.subtype
            have h0 : (0 : L) ∈ interior (L.subtype ⁻¹' C) := by
              rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
              exact ⟨ε, hε, fun z hz => hb z z.2 (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz)⟩
            obtain ⟨w, hw⟩ := lemA0_2 L (L.subtype ⁻¹' C) (φ ∘ L.subtype) h0 hφ'
            exact ⟨(w : E₂), fun z hz => hw ⟨z, hCL hz⟩ hz⟩
          have lemH2_2 : ∀ ψ : E₂ → EReal, (∀ x, ψ x ≠ ⊥) → EConvex ψ →
                ConvexOn ℝ (effDom ψ) (fun x => (ψ x).toReal) := by
            intro ψ hbot hconv
            have key : ∀ x1 ∈ effDom ψ, ∀ x2 ∈ effDom ψ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
                ψ (a • x1 + b • x2) ≤ (((a * (ψ x1).toReal + b * (ψ x2).toReal) : ℝ) : EReal) := by
              intro x1 h1 x2 h2 a b ha hb hab
              have p1 : (x1, (ψ x1).toReal) ∈ {p : E₂ × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} :=
                EReal.le_coe_toReal h1
              have p2 : (x2, (ψ x2).toReal) ∈ {p : E₂ × ℝ | ψ p.1 ≤ ((p.2 : ℝ) : EReal)} :=
                EReal.le_coe_toReal h2
              have := hconv p1 p2 ha hb hab
              simpa using this
            refine ⟨?_, ?_⟩
            · intro x1 h1 x2 h2 a b ha hb hab
              have := key x1 h1 x2 h2 a b ha hb hab
              exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this
            · intro x1 h1 x2 h2 a b ha hb hab
              have := key x1 h1 x2 h2 a b ha hb hab
              simp only [smul_eq_mul]
              have h := EReal.toReal_le_toReal this (hbot _) (EReal.coe_ne_top _)
              rw [EReal.toReal_coe] at h
              exact h
          have hconjLow1 :
              ∀ ψ : E₁ → EReal, ∀ a z, ((⟪z, a⟫_ℝ : ℝ) : EReal) - ψ z ≤ conj ψ a :=
            fun ψ a z => le_iSup (fun x => ((⟪x, a⟫_ℝ : ℝ) : EReal) - ψ x) z
          have hconjLow2 :
              ∀ ψ : E₂ → EReal, ∀ a z, ((⟪z, a⟫_ℝ : ℝ) : EReal) - ψ z ≤ conj ψ a :=
            fun ψ a z => le_iSup (fun x => ((⟪x, a⟫_ℝ : ℝ) : EReal) - ψ x) z
          have hconjLe1 :
              ∀ (ψ : E₁ → EReal) a (c : ℝ), (∀ z, ψ z ≠ ⊥) →
                (∀ z, ψ z ≠ ⊤ → ⟪z, a⟫_ℝ - (ψ z).toReal ≤ c) → conj ψ a ≤ c := by
            intro ψ a c hbot h
            apply iSup_le; intro z
            by_cases hz : ψ z = ⊤
            · rw [hz, EReal.sub_top]; exact bot_le
            · rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact h z hz
          have hconjLe2 :
              ∀ (ψ : E₂ → EReal) a (c : ℝ), (∀ z, ψ z ≠ ⊥) →
                (∀ z, ψ z ≠ ⊤ → ⟪z, a⟫_ℝ - (ψ z).toReal ≤ c) → conj ψ a ≤ c := by
            intro ψ a c hbot h
            apply iSup_le; intro z
            by_cases hz : ψ z = ⊤
            · rw [hz, EReal.sub_top]; exact bot_le
            · rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact h z hz
          have hweak : ∀ v p, conj (comp g D F) p ≤ conj g v + conj (scal v D F) p := by
            intro v p
            apply iSup_le; intro x
            by_cases hx : x ∈ D
            · have hc : comp g D F x = g (F x) := by simp [comp, hx]
              rw [hc]
              by_cases hgx : g (F x) = ⊤
              · rw [hgx, EReal.sub_top]; exact bot_le
              · have hs : scal v D F x = ((⟪v, F x⟫_ℝ : ℝ) : EReal) := by simp [scal, comp, hx]
                have k1 := hconjLow2 g v (F x)
                have k2 := hconjLow1 (scal v D F) p x
                rw [hs] at k2
                rw [← EReal.coe_toReal hgx (hg.1 _)] at k1 ⊢
                calc ((⟪x, p⟫_ℝ : ℝ) : EReal) - ((g (F x)).toReal : EReal)
                    = (((⟪F x, v⟫_ℝ : ℝ) : EReal) - ((g (F x)).toReal : EReal)) +
                      (((⟪x, p⟫_ℝ : ℝ) : EReal) - ((⟪v, F x⟫_ℝ : ℝ) : EReal)) := by
                      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
                      congr 1; rw [real_inner_comm (F x) v]; ring
                  _ ≤ _ := add_le_add k1 k2
            · have hc : comp g D F x = ⊤ := by simp [comp, hx]
              rw [hc, EReal.sub_top]; exact bot_le
          have hmain : ∀ p : E₁, ∃ v : E₂, -v ∈ polarCone K ∧
              conj g v + conj (scal v D F) p ≤ conj (comp g D F) p := by
            obtain ⟨hKne, -, hKcv, hKsm⟩ := hK
            have hK0 : (0:E₂) ∈ K := by
              obtain ⟨k, hk⟩ := hKne; simpa using hKsm k hk 0 le_rfl
            have hKadd : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K := by
              intro a ha b hb
              have := hKcv ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
              have h2 := hKsm _ this 2 (by norm_num)
              convert h2 using 1; rw [smul_add, smul_smul, smul_smul]; norm_num
            have hcompD : ∀ x ∈ D, comp g D F x = g (F x) := fun x hx => by simp [comp, hx]
            intro p
            obtain ⟨_, ⟨x0, hx0D, rfl⟩, hFx0C⟩ := h10
            have hx0 : x0 ∈ D := intrinsicInterior_subset hx0D
            obtain ⟨y00, hy00, k00, hk00, hy00e0⟩ := intrinsicInterior_subset hFx0C
            have hy00e : y00 - k00 = F x0 := hy00e0
            have hgFx0 : g (F x0) ≠ ⊤ := by
              have e : y00 - F x0 = k00 := by rw [← hy00e]; abel
              exact ne_top_of_le_ne_top hy00 (h7 x0 hx0 y00 (by rw [e]; exact hk00))
            set S := conj (comp g D F) p with hSdef
            by_cases hStop : S = ⊤
            · refine ⟨0, ?_, by rw [hStop]; exact le_top⟩
              intro x _; simp
            have hSbot : S ≠ ⊥ := by
              intro hb
              have := hconjLow1 (comp g D F) p x0
              rw [← hSdef, hb, le_bot_iff, hcompD x0 hx0, ← EReal.coe_toReal hgFx0 (hg.1 _),
                ← EReal.coe_sub] at this
              exact EReal.coe_ne_bot _ this
            set M := S.toReal with hMdef
            have hSM : S = (M : EReal) := (EReal.coe_toReal hStop hSbot).symm
            have hM : ∀ x ∈ D, ∀ y, y - F x ∈ K → g y ≠ ⊤ → ⟪x, p⟫_ℝ - (g y).toReal ≤ M := by
              intro x hx y hy hgy
              have h1 := hconjLow1 (comp g D F) p x
              have h7' := h7 x hx y hy
              have hgFx : g (F x) ≠ ⊤ := ne_top_of_le_ne_top hgy h7'
              rw [hcompD x hx, ← hSdef, hSM, ← EReal.coe_toReal hgFx (hg.1 _), ← EReal.coe_sub,
                EReal.coe_le_coe_iff] at h1
              have h2' := EReal.toReal_le_toReal h7' (hg.1 _) hgy
              linarith only [h1, h2']
            -- relative interiors
            obtain ⟨ε0, hε0, hb0⟩ := lemRi1 D x0 hx0D
            obtain ⟨εC, hεC, hbC⟩ := lemRi2 (effDom g - K) (F x0) hFx0C
            set A := KEpi K D F with hAdef
            have hAc : Convex ℝ A := hF
            have hAne : A.Nonempty := ⟨(x0, F x0), hx0, by simpa using hK0⟩
            obtain ⟨q1, hq1⟩ := (intrinsicInterior_nonempty hAc).2 hAne
            obtain ⟨r1, hr1, hb1⟩ := lemRi12 A q1 hq1
            have hq1A : q1 ∈ A := intrinsicInterior_subset hq1
            set d := x0 - q1.1 with hd
            set ε := ε0 / (2 * (‖d‖ + 1)) with hεdef
            have hd1 : (0:ℝ) < 2 * (‖d‖ + 1) := mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg d) one_pos)
            have hε : 0 < ε := div_pos hε0 hd1
            have hεd : ‖ε • d‖ < ε0 := by
              rw [norm_smul, Real.norm_of_nonneg hε.le, hεdef, div_mul_eq_mul_div,
                div_lt_iff₀ hd1]
              have h3 := mul_nonneg hε0.le (norm_nonneg d); linarith only [h3, hε0]
            set x0' := x0 + ε • d with hx0'
            have hx0'D : x0' ∈ D := by
              apply hb0
              · have := AffineMap.lineMap_mem (k := ℝ) (1 + ε) (subset_affineSpan ℝ D hq1A.1)
                  (subset_affineSpan ℝ D hx0)
                convert this using 1
                rw [AffineMap.lineMap_apply_module, hx0', hd]; module
              · rw [dist_eq_norm, hx0']; simpa using hεd
            set P0 : E₁ × E₂ := (x0', F x0') with hP0def
            have hP0 : P0 ∈ A := ⟨hx0'D, by simp [hP0def, hK0]⟩
            set μ1 := ε / (1 + ε) with hμ1def
            have hμ1 : 0 < μ1 := div_pos hε (by linarith only [hε])
            have hμ1le : μ1 ≤ 1 := by rw [hμ1def, div_le_one (by linarith only [hε] : (0:ℝ) < 1 + ε)]; linarith only [hε]
            obtain ⟨hqa, hbq⟩ := lemSeg12 A hAc P0 q1 hP0 r1 hb1 (subset_affineSpan ℝ A hq1A) μ1 hμ1 hμ1le
            set q := P0 + μ1 • (q1 - P0) with hqdef
            have hqA : q ∈ A := hbq q hqa (by rw [dist_self]; exact mul_pos hμ1 hr1)
            have hq1x : q.1 = x0 := by
              have e1 : q1.1 - x0' = -((1 + ε) • d) := by rw [hx0', hd]; module
              have e2 : μ1 * (1 + ε) = ε := by rw [hμ1def]; exact div_mul_cancel₀ ε (ne_of_gt (by linarith only [hε] : (0:ℝ) < 1 + ε))
              simp only [hqdef, hP0def, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
              rw [e1, smul_neg, smul_smul, e2, hx0']; abel
            set k := q.2 - F x0 with hkdef
            have hk : k ∈ K := by have := hqA.2; rwa [hq1x] at this
            set t := εC / (4 * (‖k‖ + εC)) with htdef
            have hk4 : (0:ℝ) < 4 * (‖k‖ + εC) := mul_pos four_pos (add_pos_of_nonneg_of_pos (norm_nonneg k) hεC)
            have ht : 0 < t := div_pos hεC hk4
            have ht1 : t ≤ 1 := by
              rw [htdef, div_le_one hk4]; linarith only [norm_nonneg k, hεC]
            have htk : t * ‖k‖ < εC / 2 := by
              rw [htdef, div_mul_eq_mul_div, div_lt_iff₀ hk4]
              have h3 := mul_nonneg hεC.le (norm_nonneg k); have h4 := mul_pos hεC hεC; linarith only [h3, h4]
            have hP00 : ((x0, F x0) : E₁ × E₂) ∈ A := ⟨hx0, by simpa using hK0⟩
            obtain ⟨haA, hba⟩ := lemSeg12 A hAc (x0, F x0) q hP00 (μ1 * r1) hbq hqa t ht ht1
            set a : E₁ × E₂ := (x0, F x0) + t • (q - (x0, F x0)) with hadef
            set yt := F x0 + t • k with hytdef
            have ha2 : a.2 = yt := by simp [hadef, hytdef, hkdef]
            have hFk : F x0 - k ∈ effDom g - K := ⟨y00, hy00, k00 + k, hKadd _ hk00 _ hk, by
              rw [← hy00e]; abel⟩
            have hytaff : yt ∈ affineSpan ℝ (effDom g - K) := by
              have := AffineMap.lineMap_mem (k := ℝ) (-t)
                (subset_affineSpan ℝ _ (intrinsicInterior_subset hFx0C)) (subset_affineSpan ℝ _ hFk)
              convert this using 1
              rw [AffineMap.lineMap_apply_module, hytdef]; module
            have hbyt : ∀ w ∈ affineSpan ℝ (effDom g - K), dist w yt < εC / 2 → w ∈ effDom g - K := by
              intro w hw hdw
              apply hbC w hw
              have : dist yt (F x0) = t * ‖k‖ := by
                rw [dist_eq_norm, hytdef, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
              linarith only [dist_triangle w yt (F x0), this, hdw, htk]
            set L1 := (affineSpan ℝ A).direction with hL1
            set L2 := (affineSpan ℝ (effDom g - K)).direction with hL2
            set T : (L1 × L2) →ₗ[ℝ] E₂ :=
              ((LinearMap.snd ℝ E₁ E₂).comp L1.subtype).coprod (-L2.subtype) with hT
            set L := LinearMap.range T with hL
            set Cd : Set E₂ := {b | ∃ x y y', (x, y) ∈ A ∧ g y' ≠ ⊤ ∧ b = y - y'} with hCd
            have hCL : Cd ⊆ L := by
              rintro b ⟨x, y, y', hxy, hy', rfl⟩
              refine ⟨(⟨(x, y) - a, AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxy) haA⟩,
                ⟨y' - yt, AffineSubspace.vsub_mem_direction
                  (subset_affineSpan ℝ _ ⟨y', hy', 0, hK0, sub_zero _⟩) hytaff⟩), ?_⟩
              simp only [hT, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.subtype_apply,
                LinearMap.snd_apply, LinearMap.neg_apply, Prod.snd_sub]
              rw [ha2]; abel
            set rA := t * (μ1 * r1) with hrA
            have hrA0 : 0 < rA := mul_pos ht (mul_pos hμ1 hr1)
            have hball : ∃ δ > 0, ∀ z ∈ L, ‖z‖ < δ → z ∈ Cd := by
              set T' := T.rangeRestrict with hT'
              have hopen : IsOpenMap T' := T'.isOpenMap_of_finiteDimensional T.surjective_rangeRestrict
              set U : Set (L1 × L2) := {q | ‖(q.1 : E₁ × E₂)‖ < rA} ∩ {q | ‖(q.2 : E₂)‖ < εC / 2} with hU
              have hUo : IsOpen U :=
                (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
                  continuous_const).inter
                (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
                  continuous_const)
              have h0 : (0 : L) ∈ T' '' U := ⟨0, ⟨by simpa using hrA0, by simpa using half_pos hεC⟩, map_zero _⟩
              obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp ((hopen U hUo).mem_nhds h0)
              refine ⟨δ, hδ, fun z hz hzn => ?_⟩
              have : (⟨z, hz⟩ : L) ∈ Metric.ball 0 δ := by
                rw [Metric.mem_ball, dist_zero_right]; exact hzn
              obtain ⟨qq, ⟨hq1', hq2'⟩, hqz⟩ := hδb this
              have hz' : z = (qq.1 : E₁ × E₂).2 - (qq.2 : E₂) := by
                have := congrArg Subtype.val hqz
                simp [T', T] at this
                rw [← this]; abel
              have h1 : a + (qq.1 : E₁ × E₂) ∈ A := by
                apply hba
                · have := AffineSubspace.vadd_mem_of_mem_direction qq.1.2 haA
                  rwa [vadd_eq_add, add_comm] at this
                · rw [dist_eq_norm, add_sub_cancel_left]; exact hq1'
              have h2 : yt + (qq.2 : E₂) ∈ effDom g - K := by
                apply hbyt
                · have := AffineSubspace.vadd_mem_of_mem_direction qq.2.2 hytaff
                  rwa [vadd_eq_add, add_comm] at this
                · rw [dist_eq_norm, add_sub_cancel_left]; exact hq2'
              obtain ⟨y', hy', k', hk', hyk0⟩ := h2
              have hyk : y' - k' = yt + (qq.2 : E₂) := hyk0
              refine ⟨(a + (qq.1 : E₁ × E₂)).1, (a + (qq.1 : E₁ × E₂)).2 + k', y', ⟨h1.1, ?_⟩, hy', ?_⟩
              · have := hKadd _ h1.2 _ hk'
                rw [sub_add_eq_add_sub] at this; exact this
              · have hy'eq : y' = yt + (qq.2 : E₂) + k' := by rw [← hyk]; abel
                rw [hz', hy'eq, Prod.snd_add, ha2]; abel
            obtain ⟨δ, hδ, hδb⟩ := hball
            have hstrict : ∀ (l m x1 y1 x2 y2 : ℝ), 0 ≤ l → 0 ≤ m → l + m = 1 → x1 < y1 → x2 < y2 →
                l * x1 + m * x2 < l * y1 + m * y2 := by
              intro l m x1 y1 x2 y2 hl hm hlm h1 h2
              rcases hl.eq_or_lt with hl0 | hl0
              · subst hl0
                have hm1 : m = 1 := by linarith only [hlm]
                subst hm1; simp only [zero_mul, one_mul, zero_add]; exact h2
              · have a1 := mul_lt_mul_of_pos_left h1 hl0; have a2 := mul_le_mul_of_nonneg_left h2.le hm; linarith only [a1, a2]
            have hgc := lemH2_2 g hg.1 hg.2.2
            set val : E₁ → E₂ → ℝ := fun x y' => -⟪x, p⟫_ℝ + (g y').toReal with hval_def
            have hval : ∀ x1 y1 y1', (x1, y1) ∈ A → g y1' ≠ ⊤ → ∀ x2 y2 y2', (x2, y2) ∈ A → g y2' ≠ ⊤ →
                ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
                (l • x1 + m • x2, l • y1 + m • y2) ∈ A ∧ g (l • y1' + m • y2') ≠ ⊤ ∧
                val (l • x1 + m • x2) (l • y1' + m • y2') ≤ l * val x1 y1' + m * val x2 y2' := by
              intro x1 y1 y1' h1 hy1 x2 y2 y2' h2 hy2 l m hl hm hlm
              refine ⟨?_, hgc.1 hy1 hy2 hl hm hlm, ?_⟩
              · have := hAc h1 h2 hl hm hlm
                simpa using this
              · have k2 := hgc.2 hy1 hy2 hl hm hlm
                simp only [smul_eq_mul] at k2
                simp only [val, inner_add_left, real_inner_smul_left]
                linarith only [k2]
            have hM' : ∀ x y, (x, y) ∈ A → g y ≠ ⊤ → -M ≤ val x y := by
              intro x y hxy hy
              have := hM x hxy.1 y hxy.2 hy
              simp only [val]; linarith only [this]
            set Rset : E₂ → Set ℝ := fun z =>
              {r | ∃ x y y', (x, y) ∈ A ∧ g y' ≠ ⊤ ∧ z = y - y' ∧ r = val x y'} with hRset
            set φ : E₂ → ℝ := fun z => sInf (Rset z) with hφ
            have hRne : ∀ z ∈ Cd, (Rset z).Nonempty := by
              rintro z ⟨x, y, y', h1, h2, rfl⟩; exact ⟨_, x, y, y', h1, h2, rfl, rfl⟩
            have hbdd : ∀ z ∈ Cd, BddBelow (Rset z) := by
              intro z hz
              set η := δ / (2 * (‖z‖ + 1)) with hη_def
              have hz1 : (0:ℝ) < 2 * (‖z‖ + 1) := mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg z) one_pos)
              have hη : 0 < η := div_pos hδ hz1
              have h1η : (0:ℝ) < 1 + η := by linarith only [hη]
              have hηz : ‖(-η) • z‖ < δ := by
                rw [norm_smul, norm_neg, Real.norm_of_nonneg hη.le]
                simp only [η]
                rw [div_mul_eq_mul_div, div_lt_iff₀ hz1]
                have h3 := mul_nonneg hδ.le (norm_nonneg z); linarith only [h3, hδ]
              obtain ⟨x2, y2, y2', h2A, h2g, hz2⟩ := hδb _ (L.smul_mem _ (hCL hz)) hηz
              refine ⟨(-M - (1 / (1 + η)) * val x2 y2') / (η / (1 + η)), ?_⟩
              rintro r ⟨x, y, y', hA, hgy, rfl, rfl⟩
              obtain ⟨kA, kg, kval⟩ := hval x y y' hA hgy x2 y2 y2' h2A h2g (η / (1 + η)) (1 / (1 + η))
                (div_pos hη h1η).le (div_pos one_pos h1η).le (by rw [← add_div, add_comm, div_self (ne_of_gt h1η)])
              have hy2eq : y2 = y2' + (-η) • (y - y') := by rw [hz2]; abel
              have heq : (η / (1 + η)) • y + (1 / (1 + η)) • y2 =
                  (η / (1 + η)) • y' + (1 / (1 + η)) • y2' := by
                rw [hy2eq, smul_add, smul_smul, smul_sub]
                have hc : 1 / (1 + η) * -η = -(η / (1 + η)) := by ring
                rw [hc, neg_smul, neg_smul]; abel
              rw [heq] at kA
              have := hM' _ _ kA kg
              rw [div_le_iff₀ (div_pos hη h1η)]
              linarith only [this, kval]
            have hCconv : Convex ℝ Cd := by
              rintro _ ⟨x1, y1, y1', h1, hy1, rfl⟩ _ ⟨x2, y2, y2', h2, hy2, rfl⟩ l m hl hm hlm
              obtain ⟨kA, kg, -⟩ := hval x1 y1 y1' h1 hy1 x2 y2 y2' h2 hy2 l m hl hm hlm
              exact ⟨_, _, _, kA, kg, by simp only [smul_sub]; abel⟩
            have hφconv : ConvexOn ℝ Cd φ := by
              refine ⟨hCconv, ?_⟩
              intro z1 hz1 z2 hz2 l m hl hm hlm
              apply le_of_forall_pos_lt_add
              intro ε' hε'
              obtain ⟨r1', ⟨x1, y1, y1', h1, hy1, hz1e, rfl⟩, hr1'⟩ :=
                exists_lt_of_csInf_lt (hRne z1 hz1) (lt_add_of_pos_right (φ z1) hε')
              obtain ⟨r2', ⟨x2, y2, y2', h2, hy2, hz2e, rfl⟩, hr2'⟩ :=
                exists_lt_of_csInf_lt (hRne z2 hz2) (lt_add_of_pos_right (φ z2) hε')
              obtain ⟨kA, kg, kval⟩ := hval x1 y1 y1' h1 hy1 x2 y2 y2' h2 hy2 l m hl hm hlm
              have hle : φ (l • z1 + m • z2) ≤ val (l • x1 + m • x2) (l • y1' + m • y2') :=
                csInf_le (hbdd _ (hCconv hz1 hz2 hl hm hlm))
                  ⟨_, _, _, kA, kg, by rw [hz1e, hz2e]; simp only [smul_sub]; abel, rfl⟩
              have hs := hstrict l m _ _ _ _ hl hm hlm hr1' hr2'
              have hlε : l * ε' + m * ε' = ε' := by rw [← add_mul, hlm, one_mul]
              simp only [smul_eq_mul]
              rw [mul_add, mul_add] at hs
              linarith only [hle, kval, hs, hlε]
            obtain ⟨w, hw⟩ := lemA2 L Cd φ hCL ⟨δ, hδ, hδb⟩ hφconv
            have hφ0 : -M ≤ φ 0 := by
              apply le_csInf (hRne 0 ⟨x0, F x0, F x0, hP00, hgFx0, (sub_self _).symm⟩)
              rintro r ⟨x, y, y', hA, hgy, h0, rfl⟩
              have hyy : y = y' := sub_eq_zero.mp h0.symm
              subst hyy
              exact hM' _ _ hA hgy
            have hkey : ∀ x y y', (x, y) ∈ A → g y' ≠ ⊤ → -M + ⟪y - y', w⟫_ℝ ≤ val x y' := by
              intro x y y' hA hgy
              have h1 : φ (y - y') ≤ val x y' :=
                csInf_le (hbdd _ ⟨x, y, y', hA, hgy, rfl⟩) ⟨x, y, y', hA, hgy, rfl, rfl⟩
              have h2 := hw (y - y') ⟨x, y, y', hA, hgy, rfl⟩
              linarith only [h1, h2, hφ0]
            have hscalD : ∀ x ∈ D, scal (-w) D F x = ((⟪-w, F x⟫_ℝ : ℝ) : EReal) := fun x hx => by
              simp [scal, comp, hx]
            have hscalN : ∀ x ∉ D, scal (-w) D F x = ⊤ := fun x hx => by simp [scal, comp, hx]
            have hscalbot : ∀ x, scal (-w) D F x ≠ ⊥ := by
              intro x; by_cases hx : x ∈ D
              · rw [hscalD x hx]; exact EReal.coe_ne_bot _
              · rw [hscalN x hx]; exact top_ne_bot
            refine ⟨-w, ?_, ?_⟩
            · rw [neg_neg]
              intro k' hk'
              by_contra hpos
              push_neg at hpos
              set B := -⟪x0, p⟫_ℝ + (g y00).toReal + M - ⟪F x0 - y00, w⟫_ℝ with hB
              set s' := (|B| + 1) / ⟪k', w⟫_ℝ with hs'
              have hs'0 : 0 ≤ s' := div_nonneg (by linarith only [abs_nonneg B]) hpos.le
              have hA' : (x0, F x0 + s' • k') ∈ A := ⟨hx0, by rw [add_sub_cancel_left]; exact hKsm _ hk' _ hs'0⟩
              have := hkey _ _ _ hA' hy00
              have e : ⟪F x0 + s' • k' - y00, w⟫_ℝ = ⟪F x0 - y00, w⟫_ℝ + s' * ⟪k', w⟫_ℝ := by
                rw [show F x0 + s' • k' - y00 = (F x0 - y00) + s' • k' by abel, inner_add_left,
                  real_inner_smul_left]
              have e2 : s' * ⟪k', w⟫_ℝ = |B| + 1 := by rw [hs']; exact div_mul_cancel₀ _ (ne_of_gt hpos)
              rw [e, e2] at this
              simp only [val] at this
              have hB2 := le_abs_self B
              linarith only [this, hB2, hB]
            · have Bin : ∀ x ∈ D, ∀ y', g y' ≠ ⊤ →
                  (⟪y', -w⟫_ℝ - (g y').toReal) + (⟪x, p⟫_ℝ - ⟪-w, F x⟫_ℝ) ≤ M := by
                intro x hx y' hy'
                have := hkey x (F x) y' ⟨hx, by rw [sub_self]; exact hK0⟩ hy'
                rw [inner_sub_left] at this
                rw [inner_neg_right, inner_neg_left, real_inner_comm (F x) w]
                simp only [val] at this
                linarith only [this]
              rw [hSM]
              have k1 : conj g (-w) ≤ ((M - (⟪x0, p⟫_ℝ - ⟪-w, F x0⟫_ℝ) : ℝ) : EReal) :=
                hconjLe2 g _ _ hg.1 (fun y' hy' => by have := Bin x0 hx0 y' hy'; linarith only [this])
              have hgr : conj g (-w) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) k1
              have hgb : conj g (-w) ≠ ⊥ := by
                intro hb
                have := hconjLow2 g (-w) y00
                rw [hb, le_bot_iff, ← EReal.coe_toReal hy00 (hg.1 _), ← EReal.coe_sub] at this
                exact EReal.coe_ne_bot _ this
              set Gs := (conj g (-w)).toReal with hGsdef
              have hGs : conj g (-w) = Gs := (EReal.coe_toReal hgr hgb).symm
              have k2 : conj (scal (-w) D F) p ≤ ((M - Gs : ℝ) : EReal) := by
                apply hconjLe1 _ _ _ hscalbot
                intro x hx
                have hxD : x ∈ D := by
                  by_contra hn; exact hx (hscalN x hn)
                rw [hscalD x hxD, EReal.toReal_coe]
                have : Gs ≤ M - (⟪x, p⟫_ℝ - ⟪-w, F x⟫_ℝ) := by
                  have := hconjLe2 g (-w) (M - (⟪x, p⟫_ℝ - ⟪-w, F x⟫_ℝ)) hg.1
                    (fun y' hy' => by have := Bin x hxD y' hy'; linarith only [this])
                  rw [hGs, EReal.coe_le_coe_iff] at this; exact this
                linarith only [this]
              rw [hGs]
              calc (Gs : EReal) + conj (scal (-w) D F) p ≤ (Gs : EReal) + ((M - Gs : ℝ) : EReal) :=
                    add_le_add le_rfl k2
                _ = M := by rw [← EReal.coe_add]; congr 1; ring
          have lemA0_1 : ∀ (V : Type u_1) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
                (C : Set V) (φ : V → ℝ), (0 : V) ∈ interior C → ConvexOn ℝ C φ →
                ∃ w : V, ∀ z ∈ C, φ 0 + ⟪z, w⟫_ℝ ≤ φ z := by
            intro V _ _ _ C φ h0 hφ'
            have hcont : ContinuousOn (φ) (interior C) := hφ'.continuousOn_interior
            set S : Set (V × ℝ) := {p | p.1 ∈ interior C ∧ (φ) p.1 < p.2} with hS
            have hSopen : IsOpen S := by
              have := ContinuousOn.isOpen_inter_preimage (f := fun p : V × ℝ => p.2 - (φ) p.1)
                (s := interior C ×ˢ Set.univ) (t := Set.Ioi 0)
                (continuous_snd.continuousOn.sub (hcont.comp continuous_fst.continuousOn
                  (fun p hp => hp.1))) (isOpen_interior.prod isOpen_univ) isOpen_Ioi
              have e : S = interior C ×ˢ Set.univ ∩
                  (fun p : V × ℝ => p.2 - (φ) p.1) ⁻¹' Set.Ioi 0 :=
                Set.ext fun p => ⟨fun h => ⟨⟨h.1, trivial⟩, sub_pos.2 h.2⟩, fun h => ⟨h.1.1, sub_pos.1 h.2⟩⟩
              rw [e]; exact this
            have hSconv : Convex ℝ S := by
              intro p hp q hq a b ha hb hab
              refine ⟨hφ'.1.interior hp.1 hq.1 ha hb hab, ?_⟩
              have h1 := hφ'.2 (interior_subset hp.1) (interior_subset hq.1) ha hb hab
              have hp2 := hp.2
              have hq2 := hq.2
              show (φ) (a • p.1 + b • q.1) < a * p.2 + b * q.2
              rw [smul_eq_mul, smul_eq_mul] at h1
              rcases ha.eq_or_lt with ha0 | ha0
              · subst ha0
                have hb1 : b = 1 := by linarith
                subst hb1
                simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul]; exact hq2
              · have k1 := mul_lt_mul_of_pos_left hp2 ha0
                have k2 := mul_le_mul_of_nonneg_left hq2.le hb
                linarith
            have hnot : ((0 : V), φ 0) ∉ S := by
              rintro ⟨_, h⟩; exact lt_irrefl _ h
            obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hnot
            have hfe : ∀ (z : V) (r : ℝ), f (z, r) = f (z, 0) + r * f (0, 1) := by
              intro z r
              have : ((z, r) : V × ℝ) = (z, 0) + r • ((0 : V), (1 : ℝ)) :=
                Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero])
                  (by rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add])
              rw [this, map_add, map_smul, smul_eq_mul]
            set s := f (0, 1)
            have hf0 : f ((0 : V), (0 : ℝ)) = 0 := by
              have : ((0 : V), (0 : ℝ)) = 0 := rfl
              rw [this, map_zero]
            have hs : s < 0 := by
              have := hf ((0 : V), φ 0 + 1) ⟨h0, lt_add_one (φ 0)⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              linarith
            have hint : ∀ z ∈ interior C, φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              by_contra hlt
              push_neg at hlt
              have := hf (z, φ 0 + f (z, 0) / (-s)) ⟨hz, hlt⟩
              rw [hfe, hfe 0 (φ 0), hf0] at this
              have e : f (z, 0) / (-s) * s = - f (z, 0) := by
                rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hs.ne, mul_one]
              rw [add_mul, e] at this
              linarith
            have hall : ∀ z ∈ C, φ 0 + f (z, 0) / (-s) ≤ φ z := by
              intro z hz
              have hmem : (1/2 : ℝ) • z ∈ interior C := by
                apply hφ'.1.openSegment_interior_self_subset_interior h0 hz
                exact ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by rw [smul_zero, zero_add]⟩
              have h1 := hint _ hmem
              have h2 := hφ'.2 (interior_subset h0) hz (show (0:ℝ) ≤ 1/2 by norm_num)
                (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
              rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at h2
              have h3 : f ((1/2 : ℝ) • z, 0) = (1/2) * f (z, 0) := by
                have : (((1/2 : ℝ) • z, (0:ℝ)) : V × ℝ) = (1/2 : ℝ) • (z, 0) :=
                  Prod.ext rfl (by rw [Prod.smul_snd, smul_zero])
                rw [this, map_smul, smul_eq_mul]
              rw [h3, mul_div_assoc] at h1
              linarith
            set ℓ : V →L[ℝ] ℝ := (-s)⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ V ℝ))
            refine ⟨(InnerProductSpace.toDual ℝ V).symm ℓ, fun z hz => ?_⟩
            have := hall z hz
            have hin : ⟪z, (InnerProductSpace.toDual ℝ V).symm ℓ⟫_ℝ = f (z, 0) / (-s) := by
              rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul, div_eq_inv_mul]
            rw [hin]; exact this
          have lemA1 : ∀ (L : Submodule ℝ E₁) (C : Set E₁) (φ : E₁ → ℝ), C ⊆ L →
                (∃ ε > 0, ∀ z ∈ L, ‖z‖ < ε → z ∈ C) → ConvexOn ℝ C φ →
                ∃ w : E₁, ∀ z ∈ C, φ 0 + ⟪z, w⟫_ℝ ≤ φ z := by
            intro L C φ hCL hball hφ
            obtain ⟨ε, hε, hb⟩ := hball
            have hφ' : ConvexOn ℝ (L.subtype ⁻¹' C) (φ ∘ L.subtype) := hφ.comp_linearMap L.subtype
            have h0 : (0 : L) ∈ interior (L.subtype ⁻¹' C) := by
              rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
              exact ⟨ε, hε, fun z hz => hb z z.2 (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz)⟩
            obtain ⟨w, hw⟩ := lemA0_1 L (L.subtype ⁻¹' C) (φ ∘ L.subtype) h0 hφ'
            exact ⟨(w : E₁), fun z hz => hw ⟨z, hCL hz⟩ hz⟩
          have lemConj1 :
              ∀ ψ : E₁ → EReal, (∀ x, ψ x ≠ ⊥) → EConvex (conj ψ) ∧ LowerSemicontinuous (conj ψ) := by
            intro ψ hbot
            refine ⟨?_, ?_⟩
            · rintro ⟨p1, t1⟩ h1 ⟨p2, t2⟩ h2 a b ha hb hab
              simp only [Set.mem_setOf_eq] at h1 h2 ⊢
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              apply hconjLe1 ψ _ _ hbot
              intro z hz
              have k1 := le_trans (hconjLow1 ψ p1 z) h1
              have k2 := le_trans (hconjLow1 ψ p2 z) h2
              rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_sub, EReal.coe_le_coe_iff] at k1 k2
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              have hb' : b = 1 - a := by linarith
              subst hb'
              nlinarith [mul_le_mul_of_nonneg_left k1 ha, mul_le_mul_of_nonneg_left k2 hb]
            · apply lowerSemicontinuous_iSup
              intro x
              induction h : ψ x using EReal.rec with
              | bot => exact absurd h (hbot x)
              | top => simp only [EReal.sub_top]; exact lowerSemicontinuous_const
              | coe r =>
                have : (fun y => ((⟪x, y⟫_ℝ : ℝ) : EReal) - (r : EReal)) =
                    fun y => ((⟪x, y⟫_ℝ - r : ℝ) : EReal) := by
                  funext y; rw [EReal.coe_sub]
                rw [this]
                exact Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp (by fun_prop))
          have heq : ∀ p, eta K D F g p = conj (comp g D F) p ∧ ∃ v, -v ∈ polarCone K ∧
              eta K D F g p = conj g v + conj (scal v D F) p := by
            intro p
            obtain ⟨v, hv, hle⟩ := hmain p
            have h1 : conj (comp g D F) p ≤ eta K D F g p := le_iInf₂ (fun v _ => hweak v p)
            have h2 : eta K D F g p ≤ conj g v + conj (scal v D F) p :=
              iInf₂_le (f := fun v (_ : v ∈ {v | -v ∈ polarCone K}) => conj g v + conj (scal v D F) p) v hv
            exact ⟨le_antisymm (h2.trans hle) h1, v, hv, le_antisymm h2 (hle.trans h1)⟩
          have hfun : eta K D F g = conj (comp g D F) := funext fun p => (heq p).1
          refine ⟨?_, fun p => (heq p).2⟩
          rw [hfun]
          obtain ⟨hKne, -, -, hKsm⟩ := hK
          have hK0 : (0:E₂) ∈ K := by
            obtain ⟨k, hk⟩ := hKne; simpa using hKsm k hk 0 le_rfl
          obtain ⟨_, ⟨x0, hx0D, rfl⟩, hFx0C⟩ := h10
          have hx0 : x0 ∈ D := intrinsicInterior_subset hx0D
          obtain ⟨y00, hy00, k00, hk00, hy00e0⟩ := intrinsicInterior_subset hFx0C
          have hy00e : y00 - k00 = F x0 := hy00e0
          have hgFx0 : g (F x0) ≠ ⊤ := by
            have e : y00 - F x0 = k00 := by rw [← hy00e]; abel
            exact ne_top_of_le_ne_top hy00 (h7 x0 hx0 y00 (by rw [e]; exact hk00))
          have hcompbot : ∀ x, comp g D F x ≠ ⊥ := by
            intro x; by_cases hx : x ∈ D
            · have : comp g D F x = g (F x) := by simp [comp, hx]
              rw [this]; exact hg.1 _
            · have : comp g D F x = ⊤ := by simp [comp, hx]
              rw [this]; exact top_ne_bot
          have haff : ∃ p, conj (comp g D F) p ≠ ⊤ := by
            have hgc := lemH2_2 g hg.1 hg.2.2
            set Dom : Set E₁ := {x | x ∈ D ∧ g (F x) ≠ ⊤} with hDom
            set ψ : E₁ → ℝ := fun x => (g (F x)).toReal with hψ
            have key : ∀ x1 ∈ Dom, ∀ x2 ∈ Dom, ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
                l • x1 + m • x2 ∈ Dom ∧ ψ (l • x1 + m • x2) ≤ l * ψ x1 + m * ψ x2 := by
              intro x1 h1 x2 h2 l m hl hm hlm
              have hc := hF (show (x1, F x1) ∈ KEpi K D F from ⟨h1.1, by simpa using hK0⟩)
                (show (x2, F x2) ∈ KEpi K D F from ⟨h2.1, by simpa using hK0⟩) hl hm hlm
              simp only [Prod.smul_mk, Prod.mk_add_mk] at hc
              obtain ⟨hcD, hcK⟩ := hc
              have h7' := h7 _ hcD _ hcK
              have hcomb : g (l • F x1 + m • F x2) ≠ ⊤ := hgc.1 h1.2 h2.2 hl hm hlm
              have hcv := hgc.2 h1.2 h2.2 hl hm hlm
              refine ⟨⟨hcD, ne_top_of_le_ne_top hcomb h7'⟩, ?_⟩
              have := EReal.toReal_le_toReal h7' (hg.1 _) hcomb
              simp only [smul_eq_mul] at hcv
              simp only [hψ]; linarith
            have hDc : Convex ℝ Dom := fun x1 h1 x2 h2 l m hl hm hlm => (key x1 h1 x2 h2 l m hl hm hlm).1
            obtain ⟨z0, hz0⟩ := (intrinsicInterior_nonempty hDc).2 ⟨x0, hx0, hgFx0⟩
            obtain ⟨ε, hε, hb⟩ := lemRi1 Dom z0 hz0
            have hz0D : z0 ∈ Dom := intrinsicInterior_subset hz0
            have hz0a : z0 ∈ affineSpan ℝ Dom := subset_affineSpan ℝ _ hz0D
            set L := (affineSpan ℝ Dom).direction with hL
            set Cs : Set E₁ := (fun u => z0 + u) ⁻¹' Dom with hCs
            set φ : E₁ → ℝ := fun u => ψ (z0 + u) with hφ
            have hCsL : Cs ⊆ L := by
              intro u hu
              have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Dom (show z0 + u ∈ Dom from hu)) hz0a
              rwa [vsub_eq_sub, add_sub_cancel_left] at this
            have hball : ∃ ε > 0, ∀ z ∈ L, ‖z‖ < ε → z ∈ Cs := by
              refine ⟨ε, hε, fun u hu hun => ?_⟩
              apply hb
              · have := AffineSubspace.vadd_mem_of_mem_direction hu hz0a
                rwa [vadd_eq_add, add_comm] at this
              · rw [dist_eq_norm, add_sub_cancel_left]; exact hun
            have ecomb : ∀ (u1 u2 : E₁) (l m : ℝ), l + m = 1 →
                z0 + (l • u1 + m • u2) = l • (z0 + u1) + m • (z0 + u2) := by
              intro u1 u2 l m hlm
              have : z0 = l • z0 + m • z0 := by rw [← add_smul, hlm, one_smul]
              rw [smul_add, smul_add]
              nth_rewrite 1 [this]; abel
            have hφc : ConvexOn ℝ Cs φ := by
              refine ⟨?_, ?_⟩
              · intro u1 h1 u2 h2 l m hl hm hlm
                show z0 + (l • u1 + m • u2) ∈ Dom
                rw [ecomb u1 u2 l m hlm]; exact (key _ h1 _ h2 l m hl hm hlm).1
              · intro u1 h1 u2 h2 l m hl hm hlm
                simp only [hφ, smul_eq_mul]
                rw [ecomb u1 u2 l m hlm]; exact (key _ h1 _ h2 l m hl hm hlm).2
            obtain ⟨w, hw⟩ := lemA1 L Cs φ hCsL hball hφc
            refine ⟨w, ne_top_of_le_ne_top (EReal.coe_ne_top (⟪z0, w⟫_ℝ - ψ z0)) ?_⟩
            have hcompbot : ∀ x, comp g D F x ≠ ⊥ := by
              intro x; by_cases hx : x ∈ D
              · have : comp g D F x = g (F x) := by simp [comp, hx]
                rw [this]; exact hg.1 _
              · have : comp g D F x = ⊤ := by simp [comp, hx]
                rw [this]; exact top_ne_bot
            apply hconjLe1 _ _ _ hcompbot
            intro x hx
            have hxD : x ∈ D := by
              by_contra hn; exact hx (by simp [comp, hn])
            have hc : comp g D F x = g (F x) := by simp [comp, hxD]
            rw [hc] at hx ⊢
            have hu : x - z0 ∈ Cs := by
              show z0 + (x - z0) ∈ Dom
              rw [add_sub_cancel]; exact ⟨hxD, hx⟩
            have := hw _ hu
            simp only [hφ, add_zero, add_sub_cancel] at this
            rw [inner_sub_left] at this
            simp only [hψ] at this ⊢
            linarith
          obtain ⟨hc1, hc2⟩ := lemConj1 (comp g D F) hcompbot
          refine ⟨?_, haff, hc1, hc2⟩
          intro p hb
          have := hconjLow1 (comp g D F) p x0
          have hc : comp g D F x0 = g (F x0) := by simp [comp, hx0]
          rw [hb, le_bot_iff, hc, ← EReal.coe_toReal hgFx0 (hg.1 _), ← EReal.coe_sub] at this
          exact EReal.coe_ne_bot _ this
