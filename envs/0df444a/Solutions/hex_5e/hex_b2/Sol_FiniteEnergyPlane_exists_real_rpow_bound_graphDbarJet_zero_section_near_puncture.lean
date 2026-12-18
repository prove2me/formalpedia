-- Prove2me | solution 1 for FiniteEnergyPlane.exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:14:48.153271+00:00
-- url     : https://prove2.me/submissions/6c203af7-2728-4854-bdc7-7de7786414dc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_bd.hex_3c.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect
import Theorems.hex_ea.hex_18.Thm_FiniteEnergyPlane_exists_rpow_bound_xiPart_ds_near_puncture
import Theorems.hex_c3.hex_d2.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_near_puncture
import Theorems.hex_c4.hex_55.Thm_FiniteEnergyPlane_graphDbarJet_weight_rescale
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos



/-!
# DEC 5eb2e1e1: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DECG

/-- The linear map `g ↦ curry⁻¹ (d ⊗ g)`. -/
def corrL (d : ℂ →L[ℝ] ℝ) : (ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :=
  ((continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ d)

lemma norm_corrL_le (d : ℂ →L[ℝ] ℝ) : ‖corrL d‖ ≤ ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  simp only [corrL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  change ‖d.smulRight u‖ ≤ ‖d‖ * ‖u‖
  rw [ContinuousLinearMap.norm_smulRight_apply]

/-- `(g, h) ↦ (g, h + T g)` as a continuous linear equivalence. -/
def shearE (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :
    (ℂ × (ℂ [×1]→L[ℝ] ℂ)) ≃L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ _ + (ContinuousLinearMap.inr ℝ ℂ _).comp
      (T.comp (ContinuousLinearMap.fst ℝ ℂ _)))
    (ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.inr ℝ ℂ _).comp
      (T.comp (ContinuousLinearMap.fst ℝ ℂ _)))
    (fun u => by ext <;> simp)
    (fun u => by ext <;> simp)

lemma shearE_apply (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) (u : ℂ × (ℂ [×1]→L[ℝ] ℂ)) :
    shearE T u = (u.1, u.2 + T u.1) := by
  ext <;> simp [shearE]

lemma norm_shearE_le (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :
    ‖(shearE T : (ℂ × (ℂ [×1]→L[ℝ] ℂ)) →L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)))‖ ≤ 1 + ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearEquiv.coe_coe, shearE_apply]
  have h1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have h2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have h3 : ‖T u.1‖ ≤ ‖T‖ * ‖u‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [Prod.norm_def]
  refine max_le (h1.trans (by nlinarith [norm_nonneg T, norm_nonneg u])) ?_
  calc ‖u.2 + T u.1‖ ≤ ‖u.2‖ + ‖T u.1‖ := norm_add_le _ _
    _ ≤ (1 + ‖T‖) * ‖u‖ := by nlinarith

/-- Multiplication by a nonzero real on `ℂ` as a continuous linear equivalence. -/
def scaleE (w : ℝ) (hw : w ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse (w • ContinuousLinearMap.id ℝ ℂ)
    (w⁻¹ • ContinuousLinearMap.id ℝ ℂ) (fun u => by simp [smul_smul, hw])
    (fun u => by simp [smul_smul, hw])

/-- `(q₁, q₂) ↦ (w q₁, q₂)` as a continuous linear equivalence. -/
def scale1E (w : ℝ) (hw : w ≠ 0) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (scaleE w hw).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

lemma scale1E_apply (w : ℝ) (hw : w ≠ 0) (q : ℂ × ℂ) : scale1E w hw q = (w • q.1, q.2) := by
  simp [scale1E, scaleE]

/-- Derivative of the rescaled chart `q ↦ c • Φ (z + w q.1, q.2)`. -/
lemma fderiv_rescaled (Φ : ℂ × ℂ → V 1) (c w : ℝ) (hw : w ≠ 0) (z : ℂ) (q : ℂ × ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ => c • Φ (z + (w : ℂ) * q.1, q.2)) q =
      c • (fderiv ℝ Φ (z + (w : ℂ) * q.1, q.2)).comp
        (scale1E w hw : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) := by
  have h1 : (fun q : ℂ × ℂ => c • Φ (z + (w : ℂ) * q.1, q.2)) =
      c • ((fun y => Φ ((z, 0) + y)) ∘ (scale1E w hw)) := by
    funext q
    simp only [Pi.smul_apply, Function.comp_apply, scale1E_apply, Prod.mk_add_mk, zero_add,
      Complex.real_smul]
  rw [h1, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearEquiv.comp_right_fderiv,
    fderiv_comp_add_left]
  simp [scale1E_apply, Complex.real_smul]

/-- The weight is at most a constant times the distance to one puncture, on the unit disk. -/
lemma cylWeight_le (Γ₀ : Finset ℂ) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    cylWeight Γ₀ z ≤ 2 ^ Γ₀.card * ‖z - w₀‖ := by
  unfold cylWeight
  rw [← Finset.mul_prod_erase Γ₀ _ hw₀]
  have hb : ∀ w ∈ Γ₀.erase w₀, ‖z - w‖ ≤ 2 := by
    intro w hw
    have hw' : w ∈ ball (0 : ℂ) 1 := hΓ (Finset.mem_of_mem_erase hw)
    rw [mem_ball_zero_iff] at hw' hz
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hp : ∏ w ∈ Γ₀.erase w₀, ‖z - w‖ ≤ 2 ^ Γ₀.card := by
    calc ∏ w ∈ Γ₀.erase w₀, ‖z - w‖ ≤ ∏ _w ∈ Γ₀.erase w₀, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hb
      _ = 2 ^ (Γ₀.erase w₀).card := by rw [Finset.prod_const]
      _ ≤ 2 ^ Γ₀.card := pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le)
  calc ‖z - w₀‖ * ∏ w ∈ Γ₀.erase w₀, ‖z - w‖ ≤ ‖z - w₀‖ * 2 ^ Γ₀.card :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = 2 ^ Γ₀.card * ‖z - w₀‖ := mul_comm _ _

end DECG

open DECG in
theorem exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ)
    (hJ₀ : IsCompatibleXiStructure H (J p₀)) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hQ : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤
          K * ‖z - w₀‖ ^ β := by
  obtain ⟨hΓsub, hsm, hne, hhol, hE, -⟩ := hu₀
  -- a punctured ball around `w₀` inside the punctured open disk
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ ((↑(Γ₀.erase w₀) : Set ℂ))ᶜ) :=
    isOpen_ball.inter (Γ₀.erase w₀).finite_toSet.isClosed.isOpen_compl
  have hmem : w₀ ∈ ball (0 : ℂ) 1 ∩ ((↑(Γ₀.erase w₀) : Set ℂ))ᶜ :=
    ⟨hΓsub hw₀, by simp⟩
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hopen w₀ hmem
  have hsub : ball w₀ r₁ \ {w₀} ⊆ ball 0 1 \ (Γ₀ : Set ℂ) := by
    rintro y ⟨hy, hyw⟩
    obtain ⟨hy1, hy2⟩ := hball hy
    refine ⟨hy1, fun hyΓ => hy2 ?_⟩
    simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at hyΓ hyw ⊢
    exact ⟨hyΓ, hyw⟩
  have hsub' : ball w₀ r₁ \ {w₀} ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    hsub.trans (Set.diff_subset_diff_left ball_subset_closedBall)
  have hfe : IsFiniteEnergyCurve H (J p₀) (ball w₀ r₁ \ {w₀}) u₀ :=
    ⟨hsm.mono hsub', fun y hy => hne y (hsub' hy), fun y hy => hhol y (hsub hy),
      lt_of_le_of_lt (iSup₂_mono fun _ _ => lintegral_mono_set hsub) hE⟩
  -- the three inputs
  obtain ⟨δD, hδD, β, hβ, K₁, hDec⟩ := exists_rpow_bound_xiPart_ds_near_puncture H hH (J p₀) hJ₀
    u₀ w₀ r₁ hr₁ hfe Q (-1) (Or.inr rfl) hQ
  obtain ⟨εB, hεB, rB, hrB, hB⟩ :=
    graphChart_rescaled_bounds_near_puncture H hH e ρ Γ₀ u₀ hΓsub c Φ hΦ w₀ hw₀
  obtain ⟨C, hC⟩ := hB 2
  obtain ⟨rG, hrG, M₁, hG⟩ :=
    exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect H hH J hsmooth p₀ C
  set K := max K₁ 0
  set M := max M₁ 0
  set L : ℝ := 2 ^ Γ₀.card
  have hK : 0 ≤ K := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := by positivity
  -- the graph chart data
  obtain ⟨hc, R, hR, hΦsm, hΦbij, hΦu, -, -⟩ := hΦ
  have hJal := jtilde_isAlmostComplexOn H hH (J p₀) hJ₀
  refine ⟨min (min δD εB) r₁, lt_min (lt_min hδD hεB) hr₁, rG, hrG, β, hβ,
    (1 + C) * M * K * (L + L ^ 2), fun z hz0 hzε p hp k hk => ?_⟩
  have hzδ : ‖z - w₀‖ < δD := lt_of_lt_of_le hzε ((min_le_left _ _).trans (min_le_left _ _))
  have hzB : ‖z - w₀‖ < εB := lt_of_lt_of_le hzε ((min_le_left _ _).trans (min_le_right _ _))
  have hzr : ‖z - w₀‖ < r₁ := lt_of_lt_of_le hzε (min_le_right _ _)
  have hzD : z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    refine hsub ⟨mem_ball_iff_norm.2 hzr, ?_⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, sub_self, norm_zero] at hz0
    exact lt_irrefl _ hz0
  obtain ⟨hzΓ, hdw, hzb⟩ := hC z hz0 hzB
  obtain ⟨hΨsm, hΨk, hΨlow, hΨinj⟩ := hzb 0 (mem_ball_self hrB)
  set w : ℝ := cylWeight Γ₀ z with hw_def
  have hwpos : 0 < w := by
    rw [hw_def, cylWeight]
    refine Finset.prod_pos fun x hx => norm_pos_iff.2 (sub_ne_zero.2 ?_)
    rintro rfl
    exact hzΓ hx
  have hw0 : w ≠ 0 := hwpos.ne'
  have hu0z : Φ (z, 0) = u₀ z := hΦu z ⟨ball_subset_closedBall hzD.1, hzD.2⟩
  have hunz : u₀ z ≠ 0 := hne z ⟨ball_subset_closedBall hzD.1, hzD.2⟩
  set cz : ℝ := ‖Φ (z, 0)‖⁻¹ with hcz_def
  have hcpos : 0 < cz := by
    rw [hcz_def, hu0z]
    exact inv_pos.2 (norm_pos_iff.2 hunz)
  have hc0 : cz ≠ 0 := hcpos.ne'
  set Ψ : ℂ × ℂ → V 1 := fun q : ℂ × ℂ => cz • Φ (z + (w : ℂ) * q.1, q.2) with hΨ
  -- the shear identity
  set T := corrL (fderiv ℝ (cylWeight Γ₀) z)
  have hfun : (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) =
      (shearE T) ∘ (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) := by
    funext p
    have h := graphDbarJet_weight_rescale Φ (Jtilde H (J p)) cz hc0
      (fun y => jtilde_smul_of_pos H hH (J p) y hcpos) Γ₀ z hzΓ 0 0 0
    have h0 : graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0 = graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0
        ((cylWeight Γ₀ z)⁻¹ • (0 : ℂ [×1]→L[ℝ] ℂ))
        (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : ℂ [×2]→L[ℝ] ℂ)) := by
      congr 1 <;> ext <;> simp
    rw [Function.comp_apply, shearE_apply]
    beta_reduce
    rw [h0, h]
    rfl
  -- the ξ-part of the rescaled chart
  set πv : ℂ → V 1 := fun ζ : ℂ =>
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (u₀ ζ) - Jtilde H (fun _ => 0) (u₀ ζ))
      (fderiv ℝ u₀ ζ 1) with hπv
  set πΨ : ℂ → V 1 := fun q : ℂ =>
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
      Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0)) with hπΨ
  -- near `0`, `z + w q` stays in the punctured disk
  have hnbhd : ∀ᶠ q in 𝓝 (0 : ℂ), z + (w : ℂ) * q ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    have hcont : Continuous fun q : ℂ => z + (w : ℂ) * q := by fun_prop
    have hopenD : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
      isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hopenD.mem_nhds hzD)
  have hopenD : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  -- the zero section of `Φ` near a point of the punctured disk
  have hzs : ∀ ζ ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ,
      fderiv ℝ Φ (ζ, 0) (v, 0) = fderiv ℝ u₀ ζ v ∧ DifferentiableAt ℝ Φ (ζ, 0) := by
    intro ζ hζ v
    have hζR : (ζ, (0 : ℂ)) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c := by
      refine ⟨⟨ball_subset_ball hR.le hζ.1, hζ.2⟩, mem_ball_self hc⟩
    have hopenW : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
      (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
    have hdiff : DifferentiableAt ℝ Φ (ζ, 0) :=
      (hΦsm.contDiffAt (hopenW.mem_nhds hζR)).differentiableAt (by simp)
    refine ⟨?_, hdiff⟩
    have heq : (fun η : ℂ => Φ (η, 0)) =ᶠ[𝓝 ζ] u₀ := by
      filter_upwards [hopenD.mem_nhds hζ] with η hη
      exact hΦu η ⟨ball_subset_closedBall hη.1, hη.2⟩
    have hcomp : fderiv ℝ (fun η : ℂ => Φ (η, 0)) ζ =
        (fderiv ℝ Φ (ζ, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) := by
      have := (hdiff.hasFDerivAt.comp ζ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ζ (0 : ℂ)))
      exact this.fderiv
    rw [← heq.fderiv_eq, hcomp]
    rfl
  -- the derivative of `Ψ` along the zero section
  have hDΨ : ∀ q : ℂ, z + (w : ℂ) * q ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) → ∀ v : ℂ,
      fderiv ℝ Ψ (q, 0) (v, 0) = (cz * w) • fderiv ℝ u₀ (z + (w : ℂ) * q) v := by
    intro q hq v
    rw [hΨ, fderiv_rescaled Φ cz w hw0 z (q, 0)]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, scale1E_apply]
    have h := (hzs _ hq (w • v)).1
    rw [h, map_smul, smul_smul]
  -- `Ψ (q, 0) = cz • u₀ (z + w q)`
  have hΨ0 : ∀ q : ℂ, z + (w : ℂ) * q ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) →
      Ψ (q, 0) = cz • u₀ (z + (w : ℂ) * q) := by
    intro q hq
    simp only [hΨ]
    rw [hΦu _ ⟨ball_subset_closedBall hq.1, hq.2⟩]
  -- radial invariance of the ξ-projection
  have hWinv : ∀ y : V 1, ∀ F : V 1 → V 1 →L[ℝ] V 1, Jtilde H F (cz • y) = Jtilde H F y :=
    fun y F => jtilde_smul_of_pos H hH F y hcpos
  have hπeq : πΨ =ᶠ[𝓝 (0 : ℂ)] fun q => (cz * w) • πv (z + (w : ℂ) * q) := by
    filter_upwards [hnbhd] with q hq
    simp only [hπΨ, hπv]
    rw [hΨ0 q hq, hWinv, hWinv, hDΨ q hq 1, map_smul]
  -- vanishing of the zero-section defect of `Ψ` for `J̃_{p₀}`
  have hdef : ∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0) = 0 := by
    filter_upwards [hnbhd] with q hq
    set ζ := z + (w : ℂ) * q
    have hζR : ζ ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨ball_subset_ball hR.le hq.1, hq.2⟩
    have hbij0 := (hΦbij ζ hζR 0 (mem_ball_self hc)).2
    -- `DΨ(q, 0)` is bijective
    have hD : fderiv ℝ Ψ (q, 0) = cz • (fderiv ℝ Φ (ζ, 0)).comp
        (scale1E w hw0 : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) := by
      rw [hΨ, fderiv_rescaled Φ cz w hw0 z (q, 0)]
    have hbijΨ : Function.Bijective (fderiv ℝ Ψ (q, 0)) := by
      rw [hD]
      have h1 : Function.Bijective ((fderiv ℝ Φ (ζ, 0)).comp
          (scale1E w hw0 : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))) := by
        rw [ContinuousLinearMap.coe_comp]
        exact hbij0.comp (scale1E w hw0).bijective
      have h2 : Function.Bijective (fun y : V 1 => cz • y) :=
        ⟨smul_right_injective _ hc0, fun y => ⟨cz⁻¹ • y, by simp [smul_smul, hc0]⟩⟩
      exact h2.comp h1
    obtain ⟨E, hE⟩ : ∃ E : (ℂ × ℂ) ≃L[ℝ] V 1, (E : (ℂ × ℂ) →L[ℝ] V 1) = fderiv ℝ Ψ (q, 0) :=
      ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ Ψ (q, 0))
        (LinearMap.ker_eq_bot_of_injective hbijΨ.1)
        (LinearMap.range_eq_top.2 hbijΨ.2), rfl⟩
    -- holomorphy at `ζ`
    have hholζ := hhol ζ hq
    have hJζ : (Jtilde H (J p₀) (u₀ ζ)).comp (Jtilde H (J p₀) (u₀ ζ)) =
        -ContinuousLinearMap.id ℝ (V 1) :=
      hJal.1.2.2 (u₀ ζ) (hne ζ ⟨ball_subset_closedBall hq.1, hq.2⟩)
    have hst : Jtilde H (J p₀) (u₀ ζ) (fderiv ℝ u₀ ζ 1) = fderiv ℝ u₀ ζ Complex.I := by
      have h0 : fderiv ℝ u₀ ζ 1 + Jtilde H (J p₀) (u₀ ζ) (fderiv ℝ u₀ ζ Complex.I) = 0 :=
        hholζ.2
      have h1 := congrArg (Jtilde H (J p₀) (u₀ ζ)) h0
      rw [map_add, map_zero] at h1
      have h2 : Jtilde H (J p₀) (u₀ ζ) (Jtilde H (J p₀) (u₀ ζ) (fderiv ℝ u₀ ζ Complex.I)) =
          -fderiv ℝ u₀ ζ Complex.I := by
        rw [← ContinuousLinearMap.comp_apply, hJζ]
        simp
      rw [h2] at h1
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)
    have hkey : Jtilde H (J p₀) (Ψ (q, 0)) (fderiv ℝ Ψ (q, 0) (1, 0)) =
        fderiv ℝ Ψ (q, 0) (Complex.I, 0) := by
      rw [hΨ0 q hq, hWinv, hDΨ q hq 1, hDΨ q hq Complex.I, map_smul, hst]
    simp only [graphDbarPoint]
    simp only [map_zero, ContinuousLinearMap.zero_apply, sub_zero]
    rw [hkey, ← hE, ContinuousLinearMap.inverse_equiv]
    simp
  -- the bound from `G`
  have hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0) := hΨsm.of_le (by exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hlow : C⁻¹ ≤ ‖Ψ (0, 0)‖ := by simpa [hΨ] using hΨlow
  have hGb := hG Ψ hΨ2 hΨk hlow hΨinj hdef p hp k hk
  -- the ξ-part bounds
  obtain ⟨hD1, hD2⟩ := hDec z hz0 hzδ
  have hπ0 : ‖πΨ 0‖ ≤ cz * w * (K * ‖u₀ z‖ * ‖z - w₀‖ ^ (β - 1)) := by
    rw [hπeq.eq_of_nhds]
    simp only [mul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hcpos hwpos)]
    exact mul_le_mul_of_nonneg_left (hD1.trans (by gcongr; exact le_max_left _ _))
      (mul_pos hcpos hwpos).le
  have hπ1 : ‖fderiv ℝ πΨ 0‖ ≤ cz * w * (w * (K * ‖u₀ z‖ * ‖z - w₀‖ ^ (β - 2))) := by
    rw [hπeq.fderiv_eq]
    have h1 : (fun q : ℂ => (cz * w) • πv (z + (w : ℂ) * q)) =
        (cz * w) • ((fun y => πv (z + y)) ∘ (scaleE w hw0)) := by
      funext q
      simp [scaleE, Complex.real_smul]
    rw [h1, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearEquiv.comp_right_fderiv,
      fderiv_comp_add_left]
    simp only [map_zero, add_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hcpos hwpos)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hcpos hwpos).le
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hsc : ‖(scaleE w hw0 : ℂ →L[ℝ] ℂ)‖ ≤ w := by
      refine ContinuousLinearMap.opNorm_le_bound _ hwpos.le fun v => ?_
      simp [scaleE, norm_smul, abs_of_pos hwpos]
    rw [mul_comm w]
    exact mul_le_mul (hD2.trans (by gcongr; exact le_max_left _ _)) hsc (norm_nonneg _)
      (by positivity)
  -- assemble
  rw [hfun, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hT : ‖T‖ ≤ C := (norm_corrL_le _).trans hdw
  have hS := norm_shearE_le T
  have hC0 : 0 ≤ 1 + ‖T‖ := by positivity
  have hGb' : ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖ ≤
      M * (‖πΨ 0‖ + ‖fderiv ℝ πΨ 0‖) :=
    hGb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the scalar estimate
  set d := ‖z - w₀‖
  have hcu : cz * ‖u₀ z‖ = 1 := by
    rw [hcz_def, hu0z]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hunz)
  have hwd : w ≤ L * d := cylWeight_le Γ₀ hΓsub w₀ hw₀ z hzD.1
  have hd1 : d * d ^ (β - 1) = d ^ β := by
    rw [mul_comm, ← Real.rpow_add_one hz0.ne']
    ring_nf
  have hd2 : d ^ 2 * d ^ (β - 2) = d ^ β := by
    rw [mul_comm, ← Real.rpow_add_natCast hz0.ne']
    norm_num
  have hsum : ‖πΨ 0‖ + ‖fderiv ℝ πΨ 0‖ ≤ K * (L + L ^ 2) * d ^ β := by
    have e1 : cz * w * (K * ‖u₀ z‖ * d ^ (β - 1)) = K * w * d ^ (β - 1) := by
      linear_combination (K * w * d ^ (β - 1)) * hcu
    have e2 : cz * w * (w * (K * ‖u₀ z‖ * d ^ (β - 2))) = K * w ^ 2 * d ^ (β - 2) := by
      linear_combination (K * w ^ 2 * d ^ (β - 2)) * hcu
    have hp1 : 0 ≤ d ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
    have hp2 : 0 ≤ d ^ (β - 2) := Real.rpow_nonneg (norm_nonneg _) _
    have hw2 : w ^ 2 ≤ L ^ 2 * d ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hwpos.le hwd 2
    calc ‖πΨ 0‖ + ‖fderiv ℝ πΨ 0‖
        ≤ K * w * d ^ (β - 1) + K * w ^ 2 * d ^ (β - 2) := by
          rw [← e1, ← e2]; exact add_le_add hπ0 hπ1
      _ ≤ K * (L * d) * d ^ (β - 1) + K * (L ^ 2 * d ^ 2) * d ^ (β - 2) := by
          gcongr
      _ = K * (L + L ^ 2) * d ^ β := by
          rw [show K * (L + L ^ 2) * d ^ β =
            K * L * (d * d ^ (β - 1)) + K * L ^ 2 * (d ^ 2 * d ^ (β - 2)) by rw [hd1, hd2]; ring]
          ring
  calc ‖((shearE T : (ℂ × (ℂ [×1]→L[ℝ] ℂ)) ≃L[ℝ] _) :
          (ℂ × (ℂ [×1]→L[ℝ] ℂ)) →L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)))‖ *
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖
      ≤ (1 + C) * (M * (K * (L + L ^ 2) * d ^ β)) := by
        refine mul_le_mul (hS.trans (by linarith)) (hGb'.trans ?_) (norm_nonneg _)
          (by linarith [norm_nonneg T])
        exact mul_le_mul_of_nonneg_left hsum hM
    _ = (1 + C) * M * K * (L + L ^ 2) * d ^ β := by ring

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ)
    (hJ₀ : IsCompatibleXiStructure H (J p₀)) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hQ : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤
          K * ‖z - w₀‖ ^ β :=
  FiniteEnergyPlane.exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture_aux H hH e ρ z₀ J hsmooth p₀ hJ₀ Γ₀ u₀ hu₀ c Φ hΦ w₀ hw₀ Q hQ
