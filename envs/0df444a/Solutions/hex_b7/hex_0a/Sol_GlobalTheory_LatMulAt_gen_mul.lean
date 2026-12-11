-- Prove2me | solution 1 for GlobalTheory.LatMulAt.gen_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:02:00.741277+00:00
-- url     : https://prove2.me/submissions/4d1b537b-2eee-4e5d-85b5-fb6e17afc974

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_b7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledLatticeCompletionSupportedInvIdealSmul
import Theorems.hex_1f.hex_45.Thm_GlobalTheory_LatMulAt_exists_int_of_mem_inv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_1d.hex_f4.Thm_GlobalTheory_FinPlLoc_pairA_mul
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.LatMulAt
variable {D : D7}
namespace GlobalTheory.LatMulAt
theorem _root_.solution (S : HSp D) (L : GlobalTheory.FinPl.Lat S) (I : GlobalTheory.SeeSaw.FI D) (v : GlobalTheory.FinPl.Pl D)
    {α β : Af D.host.F} (hα : α ∈ intAf D.host.F) (hβ : β ∈ intAf D.host.F)
    (hαv : ∀ w, ¬ w = v → evalV D.host.F w α = 0) (hβv : ∀ w, w ≠ v → evalV D.host.F w β = 0)
    {a t : D.host.E} (ha : a ∈ I) (ht : t ∈ I⁻¹) {x : Fin S.rank → D.host.E} (hx : x ∈ L) :
    (pairA D.host.F 0 β ⊗ₜ[D.host.F] t) • (fun i => pairA D.host.F 0 α ⊗ₜ[D.host.F] (a * x i)) ∈
      latV S L (· = v) := by
  obtain ⟨r, hr⟩ := exists_int_of_mem_inv ha ht
  refine AddSubgroup.subset_closure ⟨β * α, ?_, ?_, 1, rfl, r • x, L.smul_mem r hx, ?_⟩
  · intro w
    rw [map_mul]
    exact mul_mem (hβ w) (hα w)
  · intro w hw
    rw [map_mul, hβv w hw, zero_mul]
  · funext i
    rw [Pi.smul_apply, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, ← GlobalTheory.FinPlLoc.pairA_mul, Pi.smul_apply,
      Algebra.smul_def, hr, one_mul, mul_assoc]
end GlobalTheory.LatMulAt
