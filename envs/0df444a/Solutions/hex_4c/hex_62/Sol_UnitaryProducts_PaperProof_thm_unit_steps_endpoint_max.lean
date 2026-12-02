-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_unit_steps_endpoint_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:23.994751+00:00
-- url     : https://prove2.me/submissions/cbf6f1c3-b5c4-4679-b8f1-829de3c9a5c8

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_5e.hex_0d.Thm_UnitaryProducts_PaperProof_canonical_cell_variation
public import Theorems.hex_98.hex_89.Thm_UnitaryProducts_PaperProof_centered_evolution_pair
public import Theorems.hex_67.hex_5f.Thm_UnitaryProducts_PaperProof_centered_sigma
public import Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
public import Theorems.hex_36.hex_5a.Thm_UnitaryProducts_PaperProof_scalar_shift_sample_width
public import Theorems.hex_ac.hex_5c.Thm_UnitaryProducts_PaperProof_uniform_phase_error_norm
public import Theorems.hex_94.hex_d4.Thm_UnitaryProducts_PaperProof_unitLip_spec
public import Theorems.hex_db.hex_26.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_comparison
public import Theorems.hex_a1.hex_60.Thm_UnitaryProducts_PaperProof_unit_steps_uncentred
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w : ℝ) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    ∃ c₀ c₁ : ℝ,
    (c₀ = Nf w - Nf (w / 2) / 2 ∧ c₁ = c₀ / 4 + 1 / 64) ∧
    ∀ (H U : ℝ → 𝕄) (T : ℕ) (_ : 0 < T)
      (hH : IsTimeDepHamiltonian H)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hjN : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w)
      (_ : IsEvolution (fun t ↦ H (t / T)) U 0 T)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x),
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Yb : ℝ → 𝕄 := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      ∀ bstar : ℝ, unitSupNorm (fun s ↦ Hd s - bstar • (1 : 𝕄)) = L →
      let Lbar := (‖Hd 0 - bstar • (1 : 𝕄)‖ + ‖Hd 1 - bstar • (1 : 𝕄)‖) / 2
      ‖UnitaryProducts.evol (H 1) (1 / 2) * (unitProduct A T).1 *
        UnitaryProducts.evol (H 0) (-(1 / 2)) - U T‖ ≤
        (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2 + J) + ε ∧
      (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2 + J) + ε ≤
        (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24 + Nf w) * M +
          (c₁ + 2 * deriv Nf w) * L ^ 2) + ε := by
  intro Nf
  let c₀ := Nf w - Nf (w / 2) / 2
  let c₁ := c₀ / 4 + 1 / 64
  refine ⟨c₀, c₁, ⟨rfl, rfl⟩, ?_⟩
  intro H U T hT hH hc hlip hdiff hU F hF A ε Hd Yb J L M
  have hdc := hc.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  intro b hb Lbar
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    have hL : L = 0 := by simp [L, unitCenteredNorm, unitSupNorm, hz]
    have hm := unitLip_spec Hd (M := 0) (by intros; simp [hz])
    have hM : M = 0 := le_antisymm hm.2.1 hm.1
    simp [hz, hL, hM, ε, J, Yb, Lbar]
  letI : NeZero d := ⟨hdpos.ne'⟩
  have hw0 : 0 ≤ w := by simpa using hdiff 0 (Nat.zero_le T) (0 : Fin d) (0 : Fin d)
  obtain ⟨hNf, hDf⟩ := paper_series_eq hw0 hw
  have hNhalf := (paper_series_eq (x := w / 2) (by linarith) (by linarith [pi_pos])).1
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ht := hTr.ne'
  have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
  let K : ℝ → 𝕄 := fun s ↦ H s - (b * s) • (1 : 𝕄)
  let D : ℝ → 𝕄 := fun s ↦ Hd s - b • (1 : 𝕄)
  have hK : IsTimeDepHamiltonian K := fun s hs ↦
    (hH s hs).sub (Separation.isHermitian_real_smul Matrix.isHermitian_one (b * s))
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s :=
    fun s hs ↦ (hc.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hdK : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (D s) (Icc 0 1) s := by
    intro s hs
    have hscalar : HasDerivWithinAt (fun x : ℝ ↦ (b * x) • (1 : 𝕄))
        (b • (1 : 𝕄)) (Icc (0 : ℝ) 1) s := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id s).const_mul b).smul_const (1 : 𝕄)).hasDerivWithinAt
    exact (hd s hs).sub hscalar
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖D s‖ ≤ L := by
    intro s hs
    exact (norm_le_unitSupNorm (hdc.sub continuousOn_const) hs).trans_eq hb
  obtain ⟨m, hm⟩ := hlip
  have hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖D t - D s‖ ≤ M * |t - s| := by
    simpa only [D, sub_sub_sub_cancel_right] using (unitLip_spec Hd hm).2.2
  have hwidthK : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hK _ (walkCubic_sample hj)).eigenvalues p -
        (hK _ (walkCubic_sample hj)).eigenvalues q| ≤ w := by
    intro j hj p q
    exact (scalar_shift_sample_width (hH _ (walkCubic_sample hj))
      (hdiff j hj) (b * ((j : ℝ) / T))).choose_spec p q
  have hwidth : AllSampleWidth T T K hK w := by
    intro r hr p q
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
    simpa only [div_self ht, one_smul, Int.cast_natCast] using
      hwidthK j (by exact_mod_cast hr.2) p q
  obtain ⟨V, hV, heV⟩ := exists_rounded_evolution hTr hT H hH
  obtain ⟨Ub, Vb, hUb, hVb, hedist, _hVphase⟩ := centered_evolution_pair hT hU hV b
  have hcell := unit_steps_uncentred hT K D Ub Vb hK hdK hbd hLip hw hwidth hUb hVb
  dsimp only at hcell
  rw [hedist] at hcell
  have hSigma : (∑ j ∈ Finset.range T,
      ‖frameOp (K (((j : ℝ) + 1) / T)) (D (((j : ℝ) + 1) / T)) -
        frameOp (K ((j : ℝ) / T)) (D ((j : ℝ) / T))‖) = J := by
    simpa only [K, D, J, Yb, Nat.cast_add, Nat.cast_one] using centered_sigma H Hd T b hw hH hdiff
  rw [hSigma] at hcell
  have hexact : ‖V T - U T‖ ≤
      (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2 + J) := by
    apply hcell.trans_eq
    dsimp [c₀, c₁, Nf, Lbar, D]
    rw [hNf, hNhalf]
    ring
  have hσ : J ≤ frameBound w * M + 2 * frameLip w * L ^ 2 := by
    rw [← hSigma]
    calc
      _ ≤ ∑ _j ∈ Finset.range T, (frameBound w * M + 2 * frameLip w * L ^ 2) / T := by
        apply Finset.sum_le_sum
        intro j hj
        have hjT := Finset.mem_range.mp hj
        have ha := walkCubic_sample (show j ≤ T by omega)
        have hb' := walkCubic_sample (show j + 1 ≤ T by omega)
        have hh := canonical_cell_variation K D hK hdK hw0 hw hbd hLip ha hb'
          (hwidthK j (by omega)) (hwidthK (j + 1) (by omega))
        have hstep : |((j + 1 : ℕ) : ℝ) / T - (j : ℝ) / T| = 1 / T := by
          rw [Nat.cast_add, Nat.cast_one, ← sub_div]
          simp [abs_of_pos hTr]
        rw [hstep] at hh
        simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hh
      _ = _ := by simp; field_simp
  constructor
  · apply unitProduct_truncation_comparison T hH
      (fun s hs ↦ scalarEntryMap_isHermitian F hF (hH s hs)) (U T)
    rw [uniform_phase_error_norm _ _ _ _ (hH 0 (by norm_num)) (hH 1 (by norm_num))]
    simpa only [heV, div_self ht, one_smul, hhalf] using hexact
  · rw [← hNf, ← hDf] at hσ
    refine add_le_add ?_ (le_refl ε)
    have hbnd := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (2 * c₀ * Lbar + (1 / 24) * M + c₁ * L ^ 2)) hσ)
      (by positivity : 0 ≤ (1 / T : ℝ))
    exact hbnd.trans_eq (by ring)
end UnitaryProducts.PaperProof
