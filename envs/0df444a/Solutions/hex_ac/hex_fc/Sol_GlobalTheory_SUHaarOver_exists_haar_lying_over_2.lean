-- Prove2me | solution 2 for GlobalTheory.SUHaarOver.exists_haar_lying_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:12:35.156076+00:00
-- url     : https://prove2.me/submissions/8e3aed75-f2da-457c-9a48-a379faf883c4

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_06.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_UpperTriangularPreservesDiagonalIff
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_12.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetNeZeroOfIsOrth
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_a7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarIntegralEqUnitriangularChart
import Definitions.hex_43.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSpecialUnitaryLyingOverFlagDomain
import Theorems.hex_f8.hex_e0.Thm_GlobalTheory_SUHaarOver_norm_det_eq_one
import Theorems.hex_87.hex_49.Thm_GlobalTheory_FlagQuotHaar_muF_univ_ne_zero
import Theorems.hex_03.hex_af.Thm_GlobalTheory_FrameMeasureClosed_measure_statements
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_GramSchmidtCont_exists_continuous_gramSchmidt
import Theorems.hex_32.hex_cf.Thm_GlobalTheory_SatFin_muF_sat_lt_top
import Theorems.hex_20.hex_e9.Thm_GlobalTheory_UnitaryFrames_unitary_group_frames
import Theorems.hex_fb.hex_e1.Thm_GlobalTheory_UnitaryInvMeasure_continuous_diagF
import Theorems.hex_b9.hex_5c.Thm_GlobalTheory_UnitaryInvMeasure_continuous_rmul
import Theorems.hex_12.hex_2d.Thm_GlobalTheory_UnitaryInvMeasure_diagF_mem
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_UnitaryInvMeasure_diagF_unit
import Theorems.hex_ec.hex_eb.Thm_GlobalTheory_UnitaryInvMeasure_invMeas
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_UnitaryInvMeasure_orth_lmulC
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_isOrth_rmul_iff_unitary_diagonal
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.SUHaarOver
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open UnitaryInvMeasure
namespace GlobalTheory.SUHaarOver
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (x : Frame X.Ψ r) [MeasurableSpace (realSU X.Ψ X.Gm)] [BorelSpace (realSU X.Ψ X.Gm)], 1 ≤ r → IsOrth X x →
    ∃ ν : Measure (realSU X.Ψ X.Gm), ν.IsHaarMeasure ∧ ∀ φ : Frame X.Ψ r → ℝ≥0∞, Measurable φ →
      (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul y b) = φ y) →
      ∫⁻ g, φ (X.lmulC (fun τ => (((g : realSU X.Ψ X.Gm) : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x) ∂ν =
        ∫⁻ z, φ (cpt X x z) ∂muF X x := by
  intro E _ _ _ r X x _ _ hr hx
  classical
  set H := UnitaryFrames.unitarySubgroup X with hHdef
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  have hHm : ∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ) := fun _ => Iff.rfl
  obtain ⟨hLC, hSC, hfr⟩ := UnitaryFrames.unitary_group_frames.2 r X H hHm
  haveI := hLC
  haveI := hSC
  obtain ⟨-, ι, hιc, hι1, -⟩ := hfr x hx
  obtain ⟨νU, hνl, hνf, hν⟩ := invMeas FrameMeasureClosed.measure_statements.2.1
    GramSchmidtCont.exists_continuous_gramSchmidt isOrth_rmul_iff_unitary_diagonal
    (SatFin.muF_sat_lt_top FrameMeasureClosed.measure_statements.2.1)
    UnitaryFrames.unitary_group_frames.2 r X H hHm x hx
  haveI := hνl
  haveI := hνf
  let M : (X.Ψ → GL (Fin r) ℂ) → X.Ψ → Matrix (Fin r) (Fin r) ℂ := fun g τ => (g τ : Matrix (Fin r) (Fin r) ℂ)
  have hU : ∀ g : H, X.IsUnitaryC (M g.1) := fun g => g.2
  have hMmul : ∀ g h : X.Ψ → GL (Fin r) ℂ, ∀ τ, M (g * h) τ = M g τ * M h τ := fun g h τ => by
    simp only [M, Pi.mul_apply, Units.val_mul]
  have hMc : ∀ τ, Continuous fun g : X.Ψ → GL (Fin r) ℂ => M g τ := fun τ =>
    Units.continuous_val.comp (continuous_apply τ)

  let dC : H → X.Ψ → Circle := fun g τ =>
    ⟨(M g.1 τ).det, by simpa [Submonoid.unitSphere] using norm_det_eq_one X hx (hU g) τ⟩
  have hdC : ∀ g τ, ((dC g τ : Circle) : ℂ) = (M g.1 τ).det := fun _ _ => rfl
  let tU : H → Torus X := fun g τ a => if (a : ℕ) = 0 then (dC g τ)⁻¹ else 1
  let cT : Torus X → H := fun t => ι (rmul x (diagF X t))
  let cU : H → H := fun g => cT (tU g)
  have horthT : ∀ t, IsOrth X (rmul x (diagF X t)) := fun t =>
    (isOrth_rmul_iff_unitary_diagonal r X x _ hx (diagF_mem X t)).2 (diagF_unit X t)
  have hcx : ∀ t, X.lmulC (M (cT t).1) x = rmul x (diagF X t) := fun t => hι1 _ (horthT t)

  have hdCc : Continuous dC := continuous_pi fun τ =>
    Continuous.subtype_mk ((hMc τ).comp continuous_subtype_val).matrix_det _
  have htUc : Continuous tU := by
    refine continuous_pi fun τ => continuous_pi fun a => ?_
    by_cases ha : (a : ℕ) = 0
    · simp only [tU, ha, if_true]
      exact ((continuous_apply τ).comp hdCc).inv
    · simp only [tU, ha, if_false]
      exact continuous_const
  have hcTc : Continuous cT := by
    refine hιc.comp_continuous ?_ fun t => horthT t
    exact (continuous_rmul X).comp (continuous_const.prodMk (continuous_diagF X))
  have hcUc : Continuous cU := hcTc.comp htUc

  have hdetc : ∀ (g : H) τ, (M (cU g).1 τ).det * (M g.1 τ).det = 1 := by
    intro g τ
    have h1 := congrArg Matrix.det (congrFun (hcx (tU g)) τ)
    have e1 : X.lmulC (M (cU g).1) x τ = M (cU g).1 τ * mat x τ := rfl
    have e2 : rmul x (diagF X (tU g)) τ = mat x τ * mat (diagF X (tU g)) τ := rfl
    have e3 : (mat (diagF X (tU g)) τ).det = ((M g.1 τ).det)⁻¹ := by
      show (Matrix.diagonal fun a => ((tU g τ a : Circle) : ℂ)).det = _
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hr⟩ : Fin r)]
      · simp only [tU, if_true, Circle.coe_inv, hdC]
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp only [tU, this, if_false, Circle.coe_one]
      · simp
    have hx0 := UnitaryFrames.det_ne_zero_of_isOrth X hx τ
    have hg0 : (M g.1 τ).det ≠ 0 := by
      intro h0
      have := norm_det_eq_one X hx (hU g) τ
      rw [h0, norm_zero] at this
      exact zero_ne_one this

    have h2 : (M (cU g).1 τ).det * (mat x τ).det = (mat x τ).det * ((M g.1 τ).det)⁻¹ := by
      have h1' : (M (cU g).1 τ * mat x τ).det = (mat x τ * mat (diagF X (tU g)) τ).det := by
        rw [← e1, ← e2]; exact h1
      rw [Matrix.det_mul, Matrix.det_mul, e3] at h1'
      exact h1'
    have hi : (M g.1 τ).det * ((M g.1 τ).det)⁻¹ = 1 := mul_inv_cancel₀ hg0
    have h3 : (M (cU g).1 τ).det * (M g.1 τ).det = 1 := by
      apply mul_right_cancel₀ hx0
      linear_combination (M g.1 τ).det * h2 + (mat x τ).det * hi
    exact h3

  have hpmem : ∀ g : H, (g * cU g).1 ∈ realSU X.Ψ X.Gm := by
    intro g τ
    refine ⟨?_, (g * cU g).2 τ⟩
    show (M (g.1 * (cU g).1) τ).det = 1
    rw [hMmul, Matrix.det_mul, mul_comm]
    exact hdetc g τ
  let p : H → realSU X.Ψ X.Gm := fun g => ⟨(g * cU g).1, hpmem g⟩
  have hpc : Continuous p :=
    Continuous.subtype_mk (continuous_subtype_val.comp (continuous_id.mul hcUc)) _
  have hpm : Measurable p := hpc.measurable

  let incl : realSU X.Ψ X.Gm → H := fun s => ⟨s.1, fun τ => (s.2 τ).2⟩
  have hinclc : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
  have hpinv : ∀ (s : (realSU X.Ψ X.Gm)) (g : H), p (incl s * g) = s * p g := by
    intro s g
    have htU : tU (incl s * g) = tU g := by
      have hd : dC (incl s * g) = dC g := by
        funext τ
        apply Subtype.ext
        show (M (s.1 * g.1) τ).det = (M g.1 τ).det
        rw [hMmul, Matrix.det_mul, (s.2 τ).1, one_mul]
      funext τ a
      show (if (a : ℕ) = 0 then (dC (incl s * g) τ)⁻¹ else 1) = (if (a : ℕ) = 0 then (dC g τ)⁻¹ else 1)
      rw [hd]
    apply Subtype.ext
    show (incl s * g).1 * (cT (tU (incl s * g))).1 = s.1 * (g.1 * (cT (tU g)).1)
    rw [htU, Subgroup.coe_mul, mul_assoc]

  have hkey : ∀ g : H, X.lmulC (M (g * cU g).1) x = rmul (X.lmulC (M g.1) x) (diagF X (tU g)) := by
    intro g
    funext τ
    have hc := congrFun (hcx (tU g)) τ
    show M ((g : X.Ψ → GL (Fin r) ℂ) * (cU g).1) τ * mat x τ = (M g.1 τ * mat x τ) * mat (diagF X (tU g)) τ
    have hc' : M (cU g).1 τ * mat x τ = mat x τ * mat (diagF X (tU g)) τ := hc
    rw [hMmul, Matrix.mul_assoc, hc', Matrix.mul_assoc]

  set ν : Measure (realSU X.Ψ X.Gm) := νU.map p with hνdef
  have hνinv : ν.IsMulLeftInvariant := ⟨fun s => by
    have hm1 : Measurable fun h : realSU X.Ψ X.Gm => s * h := (continuous_const.mul continuous_id).measurable
    have hm2 : Measurable fun h : H => incl s * h := (continuous_const.mul continuous_id).measurable
    rw [hνdef, Measure.map_map hm1 hpm,
      show (fun h => s * h) ∘ p = p ∘ (fun h => incl s * h) from funext fun g => (hpinv s g).symm,
      ← Measure.map_map hpm hm2, map_mul_left_eq_self]⟩
  have hνfin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hνdef, Measure.map_apply hpm hK.measurableSet]
    have hC : IsCompact (Set.range cT) := isCompact_range hcTc
    have hK' : IsCompact (incl '' K) := hK.image hinclc
    refine lt_of_le_of_lt (measure_mono ?_) (hK'.mul hC.inv).measure_lt_top
    intro g hg
    refine Set.mem_mul.2 ⟨incl (p g), ⟨p g, hg, rfl⟩, (cU g)⁻¹, Set.inv_mem_inv.2 ⟨tU g, rfl⟩, ?_⟩
    have : incl (p g) = g * cU g := rfl
    rw [this, mul_inv_cancel_right]⟩
  have huniv : ν Set.univ = muF X x Set.univ := by
    have h1 := hν (fun _ => 1) measurable_const (fun _ _ _ _ => rfl)
    simp only [lintegral_const, one_mul] at h1
    rw [hνdef, Measure.map_apply hpm MeasurableSet.univ, Set.preimage_univ, h1]
  haveI := hνinv
  haveI := hνfin
  have hs := Measure.isMulLeftInvariant_eq_smul ν (Measure.haar : Measure (realSU X.Ψ X.Gm))
  have hc0 : ν.haarScalarFactor (Measure.haar : Measure (realSU X.Ψ X.Gm)) ≠ 0 := by
    intro h0
    apply FlagQuotHaar.muF_univ_ne_zero X hx
    rw [← huniv, hs, h0, zero_smul, Measure.coe_zero, Pi.zero_apply]
  refine ⟨ν, ?_, fun φ hφ hφb => ?_⟩
  · rw [hs, ENNReal.smul_def]
    exact Measure.IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top
  · have hLc : Continuous fun g : realSU X.Ψ X.Gm =>
        X.lmulC (fun τ => (((g : realSU X.Ψ X.Gm) : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x := by
      refine continuous_pi fun τ => ?_
      exact ((hMc τ).comp continuous_subtype_val).matrix_mul continuous_const
    have hm : Measurable fun g : realSU X.Ψ X.Gm =>
        φ (X.lmulC (fun τ => (((g : realSU X.Ψ X.Gm) : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x) :=
      hφ.comp hLc.measurable
    rw [hνdef, lintegral_map hm hpm, ← hν φ hφ hφb]
    refine lintegral_congr fun g => ?_
    show φ (X.lmulC (M (g * cU g).1) x) = φ (X.lmulC (M g.1) x)
    rw [hkey g]
    exact hφb _ (IC.orth_mem_dom X (orth_lmulC X (hU g) hx)) _ (diagF_mem X _)
end GlobalTheory.SUHaarOver
