-- Prove2me | solution 1 for GlobalTheory.LocGrpIff.flagFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:21:48.440719+00:00
-- url     : https://prove2.me/submissions/5d1e5e2c-d4d4-4b39-b45b-af6161c0386c

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRootExchangeParabolicAndFourierJacobiIffEntri
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizesSelfDualIffFrameMatrixStabilizes
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_LocGrpIff_transfer_back
import Theorems.hex_1b.hex_bb.Thm_GlobalTheory_LocGrpIff_tri_of_flag
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d9.hex_c5.Thm_GlobalTheory_LocGrp_flag_of_strict
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e4.hex_7d.Thm_GlobalTheory_SeeSaw_eq_coordHom_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_a3.Thm_P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrpIff
open GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.LocGrpIff
theorem _root_.solution {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
    (F₀ : Frame k S₀.rank Y₀) (F : Frame k S.rank Y) (τ : Y₀ ⊕ (Fin ρ ⊕ Fin ρ) → Y) (hτ : Function.Surjective τ)
    (t : Y₀ ⊕ (Fin ρ ⊕ Fin ρ) → k) (ht : ∀ r z, F.β r (τ z) = t z * wβ p d F₀ r z) (l l' : Y → ℕ)
    (hl : ∀ z, l (τ z) = wlev Y₀ ρ z) (hl' : ∀ r s, l s ≤ l r ↔ l' s ≤ l' r) : FlagFrame p d F l' := by
  refine ⟨fun g q hg hq => flag_of_strict p d F₀ F τ hτ t ht l hl hg fun r s hrs => ?_, fun g hg r s hrs => ?_⟩
  · rw [Matrix.sub_apply, hq r s ((hl' r s).1 hrs), sub_self]
  · obtain ⟨z, rfl⟩ := hτ r
    obtain ⟨z', rfl⟩ := hτ s
    have h := tri_of_flag p d F₀ hg z z' (by rw [← hl, ← hl]; exact (hl' _ _).2 hrs)
    have e : (mt S g).map p.π - 1 = F.β * ((coordHom S p.π F.β F.γ F.βγ F.γβ g).val - 1) * F.γ := by
      rw [(eq_coordHom_iff S p.π F.β F.γ F.βγ F.γβ g _).2 rfl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.βγ]
    rw [e] at h
    have := transfer_back F.γβ (wγ_wβ p d F₀) τ hτ t ht _ z z' h
    rwa [Matrix.sub_apply, sub_eq_zero] at this
end GlobalTheory.LocGrpIff
