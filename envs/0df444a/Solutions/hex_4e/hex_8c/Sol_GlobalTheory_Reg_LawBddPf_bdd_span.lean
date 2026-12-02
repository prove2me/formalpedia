-- Prove2me | solution 1 for GlobalTheory.Reg.LawBddPf.bdd_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:18:43.509127+00:00
-- url     : https://prove2.me/submissions/0e70c46b-2d4d-4c8e-b83b-4af80caf2c82

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Theorems.hex_16.hex_bc.Thm_GlobalTheory_Reg_LawBddPf_nrm_add_le
import Theorems.hex_34.hex_29.Thm_GlobalTheory_Reg_LawBddPf_nrm_smul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.LawBddPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {h : GenFrEx Xo c} {fn : ∀ σ : c.F →+* ℂ, FrPt Xo c (CAt σ) → Ix Dw → ℝ}
  {yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))}
namespace GlobalTheory.Reg.LawBddPf
theorem _root_.solution (G : WTZ E) (sg : c.F →+* ℂ) (S : Set (∀ Z : Comp Xo c, AC Z))
    (hS : ∀ f ∈ S, BddAbove (Set.range fun p : (Σ Z : Comp Xo c, ReciprocityTheory.ChartRestriction.G.T0.PT (Ω := Om Z) sg) =>
      nrmC fn (yP p.1) G (f p.1) p.2)) (f : ∀ Z : Comp Xo c, AC Z)
    (hf : f ∈ (letI : ∀ Z : Comp Xo c, Module (𝓞 c.F) (AC Z) := fun Z => Algebra.toModule
      Submodule.span (𝓞 c.F) S)) :
    BddAbove (Set.range fun p : (Σ Z : Comp Xo c, ReciprocityTheory.ChartRestriction.G.T0.PT (Ω := Om Z) sg) =>
      nrmC fn (yP p.1) G (f p.1) p.2) := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨Z, P⟩, rfl⟩
    have h0 := nrm_smul (fn := fn) (yP := yP) Z G (0 : Om Z) (0 : AC Z) (P : Om Z →+* ℂ)
    rw [zero_smul, map_zero, norm_zero, zero_mul] at h0
    exact h0.le
  | add x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    refine ⟨A + B, ?_⟩
    rintro _ ⟨⟨Z, P⟩, rfl⟩
    exact (nrm_add_le Z G _ _ _).trans
      (add_le_add (hA ⟨⟨Z, P⟩, rfl⟩) (hB ⟨⟨Z, P⟩, rfl⟩))
  | smul a x _ hx =>
    obtain ⟨A, hA⟩ := hx
    refine ⟨‖sg (a : c.F)‖ * A, ?_⟩
    rintro _ ⟨⟨Z, P⟩, rfl⟩
    have hP : (P : Om Z →+* ℂ).comp (algebraMap c.F (Om Z)) = sg := P.2
    have hsm : (a • x) Z = (algebraMap c.F (Om Z) (a : c.F)) • x Z := by
      rw [Pi.smul_apply, Algebra.smul_def, Algebra.smul_def]
      congr 1
    have hv : (P : Om Z →+* ℂ) (algebraMap c.F (Om Z) (a : c.F)) = sg (a : c.F) := by
      exact RingHom.congr_fun hP _
    show nrmC fn (yP Z) G ((a • x) Z) (P : Om Z →+* ℂ) ≤ _
    rw [hsm, nrm_smul, hv]
    exact mul_le_mul_of_nonneg_left (hA ⟨⟨Z, P⟩, rfl⟩) (norm_nonneg _)
end GlobalTheory.Reg.LawBddPf
