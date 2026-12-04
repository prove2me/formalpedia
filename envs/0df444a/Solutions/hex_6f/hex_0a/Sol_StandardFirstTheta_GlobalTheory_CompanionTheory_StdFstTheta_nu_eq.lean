-- Prove2me | solution 1 for StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta.nu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:51:15.527523+00:00
-- url     : https://prove2.me/submissions/93a9f1f8-f875-48fc-8ea9-88514f70eb4c

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Theorems.hex_f9.hex_08.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_toEAf_surj
import Theorems.hex_f3.hex_2e.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_finPart_eq_of_toEAf
import Theorems.hex_bf.hex_82.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_det_cong_int
import Theorems.hex_02.hex_7e.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_coe_nat
import Theorems.hex_e2.hex_34.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_hom_nsmul
import Theorems.hex_03.hex_74.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_ring_id
import Theorems.hex_8f.hex_a2.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_toEAf_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open StandardFirstTheta
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open StandardFirstTheta.GlobalTheory StandardFirstTheta.GlobalTheory.CompanionTheory StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
set_option maxHeartbeats 2000000
namespace StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
theorem _root_.solution {ν : (AE D)ˣ →* Circle} {e : AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S) {n c : ℕ}
    (hl : ∀ x, Formalism.L2.Pj.FinUnit x → (∃ y ∈ intAE D, finPart D (x : AE D) - 1 = n • y) → ν x = 1) {k : ℕ}
    {N N' Z : Matrix (Fin k) (Fin k) (EAf D)} (hN : IsIntM N) (hZ : IsIntM Z)
    (h : ∀ i j, N' i j = N i j + ((n * c : ℕ) : EAf D) * Z i j) {x x' : (AE D)ˣ} (hx : IsUnitDet e N x)
    (hx' : IsUnitDet e N' x') : ν x = ν x' := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hx'
  have hE := toEAf_mem he
  obtain ⟨hd, hd', z, hz⟩ := det_cong_int hN hZ h
  have hzv : N'.det = N.det + (n : EAf D) * (c : EAf D) * (z : EAf D) := by
    have := congrArg Subtype.val hz
    rw [← Nat.cast_mul, ← coe_nat (OO) (n * c)]
    exact this
  have hX : toEAf D (x : AE D) ∈ OO := by
    rw [a2]
    exact add_mem (sub_mem (one_mem _) hE) (mul_mem hE hd)
  have hX' : toEAf D (x' : AE D) ∈ OO := by
    rw [b2]
    exact add_mem (sub_mem (one_mem _) hE) (mul_mem hE hd')
  have hm : toEAf D (x : AE D) * toEAf D ((x⁻¹ : (AE D)ˣ) : AE D) = 1 := by
    rw [← RingHom.map_mul, Units.mul_inv, RingHom.map_one]
  have hinv : infPart D ((x⁻¹ : (AE D)ˣ) : AE D) = 1 := by
    have := congrArg (infPart D) (Units.mul_inv x)
    rwa [RingHom.map_mul, a1, one_mul, RingHom.map_one] at this
  have hinv' : ((x' * x⁻¹ : (AE D)ˣ) : AE D) = (x' : AE D) * ((x⁻¹ : (AE D)ˣ) : AE D) := rfl
  have hinv2 : (((x' * x⁻¹)⁻¹ : (AE D)ˣ) : AE D) = (x : AE D) * ((x'⁻¹ : (AE D)ˣ) : AE D) := by
    rw [_root_.mul_inv_rev, inv_inv]
    rfl
  have hr : Formalism.L2.Pj.FinUnit (x' * x⁻¹) := by
    refine ⟨?_, GlobalTheory.PlaceDatum.finPart_mem_of_toEAf ?_, GlobalTheory.PlaceDatum.finPart_mem_of_toEAf ?_⟩
    · rw [hinv', RingHom.map_mul, b1, hinv, one_mul]
    · rw [hinv', RingHom.map_mul]
      exact mul_mem hX' a3
    · rw [hinv2, RingHom.map_mul]
      exact mul_mem hX b3
  obtain ⟨w, -, hw⟩ := toEAf_surj (toEAf D e * ((c : EAf D) * (z : EAf D)) * toEAf D ((x⁻¹ : (AE D)ˣ) : AE D))
  have hwI : toEAf D w ∈ OO := by
    rw [hw]
    exact mul_mem (mul_mem hE (mul_mem (natCast_mem _ _) z.2)) a3
  have key : finPart D ((x' * x⁻¹ : (AE D)ˣ) : AE D) - 1 = n • finPart D w := by
    have e1 : finPart D (((x' * x⁻¹ : (AE D)ˣ) : AE D) - 1) = finPart D (n • w) :=
      finPart_eq_of_toEAf (by
        rw [RingHom.map_sub, RingHom.map_one, hinv', RingHom.map_mul, hom_nsmul, hw, nsmul_eq_mul]
        exact ring_id a2 b2 hzv hm)
    rw [RingHom.map_sub, RingHom.map_one, hom_nsmul] at e1
    exact e1
  have h1 := hl _ hr ⟨_, GlobalTheory.PlaceDatum.finPart_mem_of_toEAf hwI, key⟩
  rw [map_mul, map_inv] at h1
  exact (mul_inv_eq_one.1 h1).symm
end StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
