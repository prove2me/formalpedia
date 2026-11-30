-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.genL_eq_genE
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:17:58.16482+00:00
-- url     : https://prove2.me/submissions/fbbcf36b-215d-4f22-a41d-a0d1bf7a7a17

import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct

theorem aux_dec {D : D7} (x : AE D) : x = liftI (infPart D x) + lift (finPart D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [liftI, lift]
  | tmul a e =>
    show a ⊗ₜ[D.host.F] e = (pairA D.host.F a.1 0) ⊗ₜ[D.host.F] e + (pairA D.host.F 0 a.2) ⊗ₜ[D.host.F] e
    rw [← TensorProduct.add_tmul]
    congr 1
    exact Prod.ext (by show a.1 = a.1 + 0; rw [add_zero]) (by show a.2 = 0 + a.2; rw [zero_add])
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, liftI, lift]
    abel

theorem aux_fin {D : D7} (w : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (lift w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp [lift]
  | tmul a e => rfl
  | add x y hx hy => rw [lift_add, map_add, hx, hy]

theorem aux_lmul {D : D7} (u w : Af D.host.F ⊗[D.host.F] D.host.E) : (lift u : AE D) * lift w = lift (u * w) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [lift_zero, zero_mul, zero_mul, lift_zero]
  | add x y hx hy => rw [lift_add, add_mul, add_mul, lift_add, hx, hy]
  | tmul a e =>
    induction w using TensorProduct.induction_on with
    | zero => rw [lift_zero, mul_zero, mul_zero, lift_zero]
    | add x y hx hy => rw [lift_add, mul_add, mul_add, lift_add, hx, hy]
    | tmul b f =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      show (pairA D.host.F 0 a ⊗ₜ[D.host.F] e : AE D) * (pairA D.host.F 0 b ⊗ₜ[D.host.F] f) = pairA D.host.F 0 (a * b) ⊗ₜ[D.host.F] (e * f)
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      congr 1
      exact Prod.ext (by show (0 : Ainf D.host.F) * 0 = 0; rw [mul_zero]) rfl

theorem aux_comm {D : D7} (y : EAf D) :
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) ((Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem aux_comm' {D : D7} (y : Af D.host.F ⊗[D.host.F] D.host.E) :
    (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) ((Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem aux_toLift {D : D7} (y : EAf D) : toEAf D (liftE y) = y := by
  show (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) (finPart D (lift ((Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) y))) = y
  rw [aux_fin, aux_comm]

theorem aux_Emul {D : D7} (y y' : EAf D) : (liftE y : AE D) * liftE y' = liftE (y * y') := by
  unfold Formalism.IndefR.Fin.LevelGroupLemmas.Lat.liftE
  rw [aux_lmul, map_mul]

theorem aux_eqlift {D : D7} (x : AE D) (hx : infPart D x = 0) : x = lift (finPart D x) := by
  have h := aux_dec x
  rw [hx] at h
  have z : (liftI (0 : Ainf D.host.F ⊗[D.host.F] D.host.E) : AE D) = 0 := by simp [liftI]
  rw [z, zero_add] at h
  exact h
open Formalism.IndefR.Fin.LevelGroupLemmas
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
theorem _root_.solution (α : Af D.host.F) (a : D.host.E) (s : Fin S.rank → D.host.E) (t : Fin T.rank → D.host.E) :
    genL S T α a s t = genE (eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α)) (fun i => eToEAf D (t i))
      (fun k => eToEAf D (s k))  := by
  have lE : ∀ (x : D.host.E) (β : Af D.host.F), liftE (D := D) (eToEAf D x * ((1 : D.host.E) ⊗ₜ[D.host.F] β)) = pairA D.host.F 0 β ⊗ₜ[D.host.F] x := by
    intro x β
    have e : eToEAf D x * ((1 : D.host.E) ⊗ₜ[D.host.F] β) = x ⊗ₜ[D.host.F] β := by
      show (x ⊗ₜ[D.host.F] (1 : Af D.host.F) : EAf D) * ((1 : D.host.E) ⊗ₜ[D.host.F] β) = x ⊗ₜ[D.host.F] β
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]; rfl
  have sg : ∀ x : D.host.E, sR D (eToEAf D x) = eToEAf D (star x) := fun x => rfl
  ext i j
  show _ = liftE ((eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α)) * (eToEAf D (t i) * ∑ k, sR D (eToEAf D (s k)) * eToEAf D (S.gram k j)))
  show (pairA D.host.F 0 α) ⊗ₜ[D.host.F] (a * t i * ∑ k, star (s k) * S.gram k j) = _
  rw [← lE]
  congr 1
  simp only [sg, ← map_mul, ← map_sum]
  simp only [map_mul]
  ring

