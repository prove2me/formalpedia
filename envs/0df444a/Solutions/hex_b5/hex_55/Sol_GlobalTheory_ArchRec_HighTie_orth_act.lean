-- Prove2me | solution 1 for GlobalTheory.ArchRec.HighTie.orth_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:37.350508+00:00
-- url     : https://prove2.me/submissions/0f2b3443-3ba4-4787-b868-694fafc8b081

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelIsometryUnitHighestVectorIff
import Theorems.hex_06.hex_30.Thm_GlobalTheory_ArchRec_HighTie_phi_mem_Kset
import Theorems.hex_6e.hex_1f.Thm_GlobalTheory_ArchRec_HighTie_tie_orth
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_CoverDS_exists_decomp
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RealPar_KStabLie_expt_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.HighTie
open GlobalTheory.RealPar.TorusWt GlobalTheory.RealPar.KStabLie GlobalTheory.CoverKGen
variable {p q n : ℕ} {T : GrpData p q}
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {R : DSRep T}
  {br cj : Bool} {e : Ix p q ≃ Fin V.rank} {m : ℤ} {U : M.H τ → R.U.H}
namespace GlobalTheory.ArchRec.HighTie
theorem _root_.solution (h : Comparison₂ R M τ br cj e m U) (he : SignCompat (M.ε τ) e) {F : Submodule ℂ (M.H τ)}
    (hF : IsKStableOn (M.ε τ) (M.σ τ) F) {x y : M.H τ} (hx : x ∈ F) (hy : ∀ z ∈ F, ⟪y, z⟫_ℂ = 0) {v : R.HK.V}
    (hv : U x = R.ι v) {Z : Mat p q} (hZ : IsKC Z) : ⟪U y, R.ι (R.HK.act Z v)⟫_ℂ = 0 := by
  have key : ∀ X ∈ upq p q, IsKC X → ⟪U y, R.ι (R.HK.act X v)⟫_ℂ = 0 := by
    intro X hX hXK
    have h3 := ((innerSL ℂ (U y)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (R.der X hX v)
    have h4 : (((innerSL ℂ (U y)).restrictScalars ℝ) ∘ fun t : ℝ => R.U.π (T.expt (t • X)) (R.ι v)) = fun _ => 0 := by
      funext t
      change ⟪U y, R.U.π (T.expt (t • X)) (R.ι v)⟫_ℂ = 0
      rw [← hv, h.grp, inner_smul_right,
        tie_orth h (hy _ (hF _ (phi_mem_Kset he br (expt_mem T hX hXK t)) _ hx)), mul_zero]
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const _ _)
  obtain ⟨X, Y, hX, hXK, hY, hYK, rfl⟩ := exists_decomp hZ
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_right,
    inner_smul_right, key X hX hXK, key Y hY hYK, mul_zero, add_zero]
end GlobalTheory.ArchRec.HighTie
