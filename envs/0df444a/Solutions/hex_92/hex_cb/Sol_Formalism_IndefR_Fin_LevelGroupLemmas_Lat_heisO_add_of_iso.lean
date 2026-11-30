-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.heisO_add_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:17:55.085165+00:00
-- url     : https://prove2.me/submissions/94aa50c1-7d9c-4adc-8be6-b842fad235f3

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

open Formalism.IndefR.Fin.LevelGroupLemmas Formalism.L2.DIV

theorem aux_hO_add_r {D : D7} (S T : HSp D) (x y y' : WO S T) : hO S T x (y + y') = hO S T x y + hO S T x y' := by
  unfold hO
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  have e : (y + y' : WO S T) c b = y c b + y' c b := rfl
  rw [e, map_add]; ring

theorem aux_hO_add_l {D : D7} (S T : HSp D) (x x' y : WO S T) : hO S T (x + x') y = hO S T x y + hO S T x' y := by
  unfold hO
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  have e : (x + x' : WO S T) d a = x d a + x' d a := rfl
  rw [e]; ring

theorem aux_sym_r {D : D7} (S T : HSp D) (x y y' : WO S T) : symplOH S T x (y + y') = symplOH S T x y + symplOH S T x y' := by
  unfold symplOH symplO
  rw [aux_hO_add_r, mul_add, map_add, mul_add]

theorem aux_sym_l {D : D7} (S T : HSp D) (x x' y : WO S T) : symplOH S T (x + x') y = symplOH S T x y + symplOH S T x' y := by
  unfold symplOH symplO
  rw [aux_hO_add_l, mul_add, map_add, mul_add]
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
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {a b : WO S T} (hab : symplOH S T a b = 0)
    (f : WO S T → ℂ) : heisO ψ S T (a + b) f = heisO ψ S T a (heisO ψ S T b f)  := by
  funext w
  simp only [heisO]
  have e1 : symplOH S T w (a + b) = symplOH S T w a + symplOH S T w b := aux_sym_r S T w a b
  have e2 : symplOH S T (w + a) b = symplOH S T w b := by
    rw [aux_sym_l, hab, add_zero]
  rw [e1, e2, AddChar.map_add_eq_mul, ← add_assoc]
  ring

