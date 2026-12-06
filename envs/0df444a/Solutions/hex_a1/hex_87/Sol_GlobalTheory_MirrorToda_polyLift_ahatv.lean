-- Prove2me | solution 1 for GlobalTheory.MirrorToda.polyLift_ahatv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:46:40.28772+00:00
-- url     : https://prove2.me/submissions/708a6ecb-6735-4dc7-994c-e2063076a6a1

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_05.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLif
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_one_uw
import Theorems.hex_d4.hex_17.Thm_Formalism_FourierDecayAlt_P_JCx2_rma_isDom_omPlus
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_df.hex_f3.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_one
import Theorems.hex_7b.hex_39.Thm_Formalism_FourierDecayAlt_P_Qx3_uh_inv_eq
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr
import Theorems.hex_47.hex_66.Thm_Formalism_FourierDecayAlt_P_TLB_nice_of_cpt
import Theorems.hex_8d.hex_14.Thm_Formalism_FourierDecayAlt_P_TLB_wCell_om
import Theorems.hex_b1.hex_cc.Thm_Formalism_FourierDecayAlt_P_bessel_function_finite_class
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_HatNF_MinorPoly_minor_polyOp
import Theorems.hex_70.hex_ad.Thm_GlobalTheory_MirrorToda_cell_radial
import Theorems.hex_19.hex_25.Thm_GlobalTheory_MirrorToda_coefV_poly
import Theorems.hex_b1.hex_b3.Thm_GlobalTheory_MirrorToda_jf_aav
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MirrorToda
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (d.L.Ahatv y) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d _ hNF y
  set ℓ : ℂ := (y : ℂ) - ((2 * P.r + P.k : ℕ) : ℂ) / 2 with hℓ
  obtain ⟨Θ, hΘ, hap⟩ := GlobalTheory.HatNF.MinorPoly.minor_polyOp Wp Wq P.k P.r P.r P.r (Fin P.r → Fin (2 * P.r + P.k + 1)) (fun Bi => Bi)
    (fun _ => C3.sR P.k P.r P.r le_rfl) (ℓ + (P.r : ℂ) - 1) (coefV P.k P.r) (coefV_poly P.k P.r)
  refine ⟨Θ, fun T hT => ?_, fun F hF Φ hΦ x hx => ?_⟩
  · obtain ⟨h1, Pp, h2, h3⟩ := hΘ T hT
    exact ⟨by omega, Pp, Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra.pd_mono (by nlinarith) h2, h3⟩
  · have hG : ∀ g ∈ B.GV P.k P.r, B.opApply Θ F g = (1 : ℂ) • C3.AAvop P.k P.r P.r le_rfl ℓ F g := by
      intro g hg
      rw [hap F g hg Set.univ isOpen_univ trivial (by rw [Set.inter_univ]; exact hF.1), one_smul]
      unfold C3.AAvop coefV
      rw [Formalism.FourierDecayAlt.P.Qx3.uh_inv_eq hg]
      refine Finset.sum_congr rfl fun Bi _ => ?_
      split_ifs
      · rfl
      · rw [zero_smul]
    have hOm := Formalism.FourierDecayAlt.P.TLB.wCell_om Bs hx
    obtain ⟨ε, hε, hn⟩ := Formalism.FourierDecayAlt.P.TLB.nice_of_cpt hF
    obtain ⟨hS, hL, hR, -⟩ := Formalism.FourierDecayAlt.P.bessel_function_finite_class P.k P.r Wp Wq Bs F ε hε hn
    have hDom := Formalism.FourierDecayAlt.P.JCx2.rma_isDom_omPlus (k := P.k) (r := P.r) Bs.z_mem Bs.z'_mem
    have h1S : ∀ w : Fin (2 * P.r + P.k + 1) → ℂ, ∀ n ∈ Q.Nlev P.k P.r 0, n ∈ Q.Slev P.k P.r w 0 :=
      fun w n hn => ⟨1, Formalism.FourierDecayAlt.P.BigCellZetaMinors.one_uw w, n, hn, (Matrix.one_mul n).symm⟩
    have key := cell_radial hDom.1 Bs.z_mem Bs.z'_mem
      (fun g hg n hn => by
        have := hDom.2 g hg n (h1S _ n hn) 1
          (h1S _ 1 ⟨(Formalism.QuantumDeterminants.nSubgroup P.k P.r).1, Formalism.FourierDecayAlt.P.Qx3.glev_one _⟩)
        rwa [Matrix.mul_one] at this)
      hS hL hR hx.2.1 (fun c hc => (Formalism.FourierDecayAlt.P.TLB.wCell_om Bs (x := (c, x.2)) ⟨hc, hx.2⟩).2)
      X d.L hNF.1 (y : ℂ) Φ (fun c hc => hΦ (c, x.2) ⟨hc, hx.2⟩) x.1 hx.1
    rw [key]
    unfold Q.resG
    rw [Formalism.FourierDecayAlt.P.Qx8.JF_congr Bs hG hOm.1, one_smul, jf_aav Bs hF ℓ hOm]
