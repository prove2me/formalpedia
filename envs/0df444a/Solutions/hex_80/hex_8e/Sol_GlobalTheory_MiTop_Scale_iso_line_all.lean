-- Prove2me | solution 1 for GlobalTheory.MiTop.Scale.iso_line_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:30.011741+00:00
-- url     : https://prove2.me/submissions/252983e1-cec6-4528-ac6b-ef24bf51e7b9

import Mathlib
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedP
import Definitions.hex_18.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmulOfMemFlagSubOne
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_f1.hex_99.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemGluedIff
import Theorems.hex_ee.hex_57.Thm_GlobalTheory_MiTop_Scale_iso_step
import Theorems.hex_7a.hex_57.Thm_GlobalTheory_MiTop_Scale_core_line_all
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}
variable {c : Comm D} {v : VCom c} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} {o : TDat c k ι}
namespace GlobalTheory.MiTop.Scale
theorem _root_.solution (hc : c.Is) (hs : ShapeOff v o) (hp : TopPrim v o) (hr : ∀ j, j + 2 * 0 + 2 = D.R.m → 0 < (c.X (j + 1)).rank)
    {lam : D.host.E} (hlam : lam ≠ 0) (hτ : ∀ j h, v.τ j h *ᵥ o.ζ₀ = lam • (c.bes j 0 h).ζ) {x : Pl D} {α : (AE D)ˣ}
    (hα : ∀ (S : HSp D) (L : Lat S) y, y ∈ latA S L (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV S L (· = x))
    (hψ : ∀ s ∈ idAt D (· = x), (∀ o ∈ intAt D (· = x), psiE c.ψ (s * o) = 1) ↔
      (((xiU D * α * cU α)⁻¹ : (AE D)ˣ) : AE D) * s ∈ intAt D (· = x)) (ρ j : ℕ) (h : j + 2 * ρ + 2 = D.R.m) (i : Fin ρ) :
    ∀ a ∈ idAt D (· = x), colMul (c.bes j ρ h).d.jX i a ∈ latV (c.V j) (v.N j) (· = x) ↔
      ((((xiU D * α * cU α) ^ (ρ - i.1) * ((α * (xiU D * cU α)⁻¹) ^ (ρ + 1) * inU lam hlam))⁻¹ : (AE D)ˣ) : AE D) * a ∈
        intAt D (· = x) := by
  obtain ⟨σ, rfl⟩ : ∃ σ, ρ = σ + 1 := ⟨ρ - 1, by have := i.2; omega⟩
  have hi := i.2
  have e : (xiU D * α * cU α) ^ (σ + 1 - i.1) * ((α * (xiU D * cU α)⁻¹) ^ (σ + 1 + 1) * inU lam hlam) =
      (xiU D * α * cU α) ^ (σ - i.1) * (α * (α * ((α * (xiU D * cU α)⁻¹) ^ (σ + 1) * inU lam hlam))) := by
    rw [show σ + 1 - i.1 = σ - i.1 + 1 by omega, pow_succ _ (σ - i.1), pow_succ' _ (σ + 1), mul_right_comm (xiU D) α]
    generalize xiU D * cU α = t
    generalize (α * t⁻¹) ^ (σ + 1) = w
    rw [mul_assoc, mul_assoc (α * t⁻¹), mul_comm t α, mul_comm α t⁻¹, mul_assoc α t, mul_assoc t⁻¹, mul_inv_cancel_left]
  rw [e]
  exact iso_step hα hψ ((hs.good x).bf j (σ + 1) h) ((hs.good x).fb j σ h) (core_line_all hc hs hp hr hlam hτ hα σ _ (idx_step h))
    (σ - i.1) i (by omega)
end GlobalTheory.MiTop.Scale
