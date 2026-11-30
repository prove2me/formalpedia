-- Prove2me | solution 1 for RegMT.Classif.Supplement.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:27.941336+00:00
-- url     : https://prove2.me/submissions/759401d1-b861-4b83-a851-68335f4a07db

import Mathlib
import Definitions.hex_f0.hex_fd.Def_RegMT_Classif_Supplement_Support

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Z : Set V) (hclosed : IsClosed Z) (hconvex : Convex ℝ Z)
    (a γ : ℝ) (hγ : 0 ≤ γ) (β : V →L[ℝ] ℝ) (center : V) :
    (⨆ z ∈ Z, ((a * β z - γ * ‖z - center‖ : ℝ) : EReal)) =
      ⨅ p : V →L[ℝ] ℝ, ⨅ (_ : ‖p‖ ≤ γ),
        support Z (a • β - p) + (p center : EReal) := by
          apply le_antisymm
          · -- weak duality
            refine le_iInf fun p => le_iInf fun hp => iSup₂_le fun z hz => ?_
            have h1 : a * β z - γ * ‖z - center‖ ≤ (a • β - p) z + p center := by
              have : p (z - center) ≤ γ * ‖z - center‖ :=
                (le_abs_self _).trans ((p.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
              simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
                map_sub] at this ⊢
              linarith
            have h2 : (((a • β - p) z : ℝ) : EReal) ≤ support Z (a • β - p) :=
              le_iSup₂ (f := fun z (_ : z ∈ Z) => (((a • β - p) z : ℝ) : EReal)) z hz
            calc ((a * β z - γ * ‖z - center‖ : ℝ) : EReal)
                ≤ (((a • β - p) z + p center : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h1
              _ = (((a • β - p) z : ℝ) : EReal) + (p center : EReal) := EReal.coe_add _ _
              _ ≤ support Z (a • β - p) + (p center : EReal) := by gcongr
          · rcases Z.eq_empty_or_nonempty with hZ | ⟨z0, hz0⟩
            · subst hZ
              refine iInf_le_of_le 0 (iInf_le_of_le (by simpa using hγ) ?_)
              simp [support]
            set L := (⨆ z ∈ Z, ((a * β z - γ * ‖z - center‖ : ℝ) : EReal)) with hL
            by_cases htop : L = ⊤
            · rw [htop]; exact le_top
            have hmem : ∀ z ∈ Z, ((a * β z - γ * ‖z - center‖ : ℝ) : EReal) ≤ L := fun z hz =>
              le_iSup₂ (f := fun z (_ : z ∈ Z) => ((a * β z - γ * ‖z - center‖ : ℝ) : EReal)) z hz
            have hbot : L ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hmem z0 hz0)
            set s := L.toReal with hs
            have hLs : L = (s : EReal) := (EReal.coe_toReal htop hbot).symm
            have hle : ∀ z ∈ Z, a * β z - γ * ‖z - center‖ ≤ s := by
              intro z hz
              have := hmem z hz
              rw [hLs] at this
              exact_mod_cast this
            obtain ⟨p, hp, hpZ⟩ : ∃ p : V →L[ℝ] ℝ, ‖p‖ ≤ γ ∧ ∀ z ∈ Z, a * β z - p (z - center) ≤ s := by
              let A : Set (V × ℝ) := {x | γ * ‖x.1 - center‖ < x.2}
              let B : Set (V × ℝ) := {x | x.1 ∈ Z ∧ x.2 ≤ a * β x.1 - s}
              have hAc : Convex ℝ A := by
                have hf : ConvexOn ℝ Set.univ (fun z : V => γ * ‖z - center‖) := by
                  have := ((convexOn_univ_norm (E := V)).translate_right (-center)).smul hγ
                  simpa [Function.comp_def, neg_add_eq_sub] using this
                simpa [A] using hf.convex_strict_epigraph
              have hAo : IsOpen A := isOpen_lt (by fun_prop) continuous_snd
              have hBc : Convex ℝ B := by
                have hf : ConcaveOn ℝ Z (fun z : V => a * β z - s) := by
                  have := (((a • β : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ).concaveOn hconvex).add_const (-s)
                  exact this.congr (fun z _ => by simp [sub_eq_add_neg])
                exact hf.convex_hypograph
              have hdisj : Disjoint A B := by
                rw [Set.disjoint_left]
                rintro x hxA ⟨hxZ, hxB⟩
                have := hle x.1 hxZ
                simp only [A, Set.mem_setOf_eq] at hxA
                linarith
              obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open hAc hAo hBc hdisj
              set q : V →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ V ℝ) with hq
              set lam := f ((0 : V), (1 : ℝ)) with hlam
              have hf_apply : ∀ z t, f (z, t) = q z + t * lam := by
                intro z t
                have : ((z, t) : V × ℝ) = (z, (0:ℝ)) + t • ((0:V), (1:ℝ)) := by ext <;> simp
                rw [this, map_add, map_smul]
                simp [q, smul_eq_mul]
                try (left; rfl)
              have hA' : ∀ z t, γ * ‖z - center‖ < t → q z + t * lam < u := by
                intro z t ht
                rw [← hf_apply]
                exact hfA _ ht
              have hB' : ∀ z ∈ Z, u ≤ q z + (a * β z - s) * lam := by
                intro z hz
                rw [← hf_apply]
                exact hfB _ ⟨hz, le_rfl⟩
              have hlamneg : lam < 0 := by
                have h1 := hA' z0 (γ * ‖z0 - center‖ + 1) (by linarith)
                have h2 := hB' z0 hz0
                have h3 := hle z0 hz0
                by_contra hc
                push_neg at hc
                nlinarith
              set μ := -lam with hμ
              have hμpos : 0 < μ := by linarith
              have hlam0 : lam ≠ 0 := hlamneg.ne
              have hqc : q center ≤ u := by
                by_contra hc
                push_neg at hc
                have := hA' center ((q center - u) / μ) (by
                  simp only [sub_self, norm_zero, mul_zero]; positivity)
                have e : (q center - u) / μ * lam = -(q center - u) := by
                  rw [hμ]; field_simp
                linarith
              have hqw : ∀ w, q w ≤ γ * ‖w‖ * μ := by
                intro w
                by_contra hc
                push_neg at hc
                set d := q w - γ * ‖w‖ * μ with hd
                have hdpos : 0 < d := by linarith
                set r := (|u - q center| + 2) / d with hr
                have hrpos : 0 < r := by positivity
                have := hA' (center + r • w) (γ * (r * ‖w‖) + 1 / μ) (by
                  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
                  have : 0 < 1 / μ := by positivity
                  linarith)
                rw [map_add, map_smul, smul_eq_mul] at this
                have e1 : r * d = |u - q center| + 2 := by rw [hr]; field_simp
                have e2 : (γ * (r * ‖w‖) + 1 / μ) * lam = - (γ * (r * ‖w‖) * μ) - 1 := by
                  rw [hμ]; field_simp; ring
                have e3 : r * q w = r * d + γ * (r * ‖w‖) * μ := by rw [hd]; ring
                have := le_abs_self (u - q center)
                linarith
              refine ⟨μ⁻¹ • q, ?_, ?_⟩
              · refine ContinuousLinearMap.opNorm_le_bound _ hγ fun w => ?_
                rw [Real.norm_eq_abs, abs_le]
                have h1 := hqw w
                have h2 := hqw (-w)
                rw [map_neg, norm_neg] at h2
                simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
                have hμi : 0 < μ⁻¹ := inv_pos.mpr hμpos
                constructor
                · have : μ⁻¹ * (-(q w)) ≤ μ⁻¹ * (γ * ‖w‖ * μ) := mul_le_mul_of_nonneg_left h2 hμi.le
                  have e : μ⁻¹ * (γ * ‖w‖ * μ) = γ * ‖w‖ := by field_simp
                  linarith
                · have : μ⁻¹ * q w ≤ μ⁻¹ * (γ * ‖w‖ * μ) := mul_le_mul_of_nonneg_left h1 hμi.le
                  have e : μ⁻¹ * (γ * ‖w‖ * μ) = γ * ‖w‖ := by field_simp
                  linarith
              · intro z hz
                have h1 := hB' z hz
                simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub]
                have h2 : (a * β z - s) * μ ≤ q z - q center := by
                  have : (a * β z - s) * lam = -((a * β z - s) * μ) := by rw [hμ]; ring
                  linarith
                have h3 : a * β z - s ≤ μ⁻¹ * (q z - q center) := by
                  rw [le_inv_mul_iff₀ hμpos]; linarith
                linarith
            rw [hLs]
            refine iInf_le_of_le p (iInf_le_of_le hp ?_)
            have hsup : support Z (a • β - p) ≤ ((s - p center : ℝ) : EReal) := by
              refine iSup₂_le fun z hz => ?_
              have := hpZ z hz
              rw [map_sub] at this
              have : (a • β - p) z ≤ s - p center := by
                simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
                linarith
              exact_mod_cast this
            calc support Z (a • β - p) + (p center : EReal)
                ≤ ((s - p center : ℝ) : EReal) + (p center : EReal) := by gcongr
              _ = (s : EReal) := by rw [← EReal.coe_add]; congr 1; ring
