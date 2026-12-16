-- Prove2me | solution 1 for GlobalTheory.MiTop.Scale.prim_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:08.775507+00:00
-- url     : https://prove2.me/submissions/20dca888-96c3-4eda-9527-1915504564c6

import Mathlib
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedP
import Definitions.hex_18.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmulOfMemFlagSubOne
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_f1.hex_99.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemGluedIff
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_2f.hex_6b.Thm_GlobalTheory_FinPlLoc_latV_idAt
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_84.hex_e7.Thm_GlobalTheory_GoodPos_colMul_id
import Theorems.hex_57.hex_b5.Thm_GlobalTheory_GoodPos_smul_colMul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_b3.hex_3e.Thm_GlobalTheory_IwaPlace_SDStable_smul_mem
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
namespace GlobalTheory.MiTop.Scale
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} (hL : IsSelfDualC S L) {x : Pl D}
    (hp : PrimAt ψ d L x) {cc b : (AE D)ˣ} (hψ : ∀ s ∈ idAt D (· = x), (∀ o ∈ intAt D (· = x), psiE ψ (s * o) = 1) ↔
      ((cc⁻¹ : (AE D)ˣ) : AE D) * s ∈ intAt D (· = x)) {i j : Fin ρ} (hij : j.1 = i.1 + 1)
    (hj : ∀ a ∈ idAt D (· = x), colMul d.jX j a ∈ latV S L (· = x) ↔ ((b⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x)) :
    ∀ a ∈ idAt D (· = x), colMul d.jX i a ∈ latV S L (· = x) ↔ (((cc * b)⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x) := fun a ha => by
  have he := idem_mem_intAt (D := D) (· = x)
  have hs := Ideal.mul_mem_left _ ((b⁻¹ : (AE D)ˣ) : AE D) ha
  rw [mul_inv, Units.val_mul, mul_assoc, ← hψ _ hs, ← hp i j hij _ hs]
  refine ⟨fun h t ht => ?_, fun h => ?_⟩
  · have := GlobalTheory.IwaPlace.SDStable.smul_mem D S x _ (LocSD.isSDAt_latV D S L x hL) _ ((hj t (colMul_id d j (latV_idAt ht))).1 ht) _ h
    rwa [smul_colMul, mul_right_comm] at this
  · have := h _ ((hj _ (Ideal.mul_mem_left _ (b : AE D) he.1)).2 (by rwa [Units.inv_mul_cancel_left]))
    rwa [mul_mul_mul_comm, Units.inv_mul, one_mul, mul_comm, (mem_idAt_iff _ a).1 ha] at this
end GlobalTheory.MiTop.Scale
