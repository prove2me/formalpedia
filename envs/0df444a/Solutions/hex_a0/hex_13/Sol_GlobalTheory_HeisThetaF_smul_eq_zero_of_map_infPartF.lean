-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.smul_eq_zero_of_map_infPartF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T16:00:29.194617+00:00
-- url     : https://prove2.me/submissions/037e87b3-79e7-4e3d-b2f7-0a28f0ee6cad

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {nS nT : ℕ} {u : WOF F E nS nT} (hu : u.map (infPartF F E) = 0) :
    pairA F 1 0 • u = 0 := by
  let L2 : Ainf F →ₗ[F] AF F :=
    { toFun := fun x => pairA F x 0
      map_add' := fun x y => Prod.ext rfl (add_zero (0 : Af F)).symm
      map_smul' := fun c x => Prod.ext rfl (smul_zero c).symm }
  have key : ∀ z : AEF F E, pairA F 1 0 • z = TensorProduct.map L2 LinearMap.id (infPartF F E z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h1 : pairA F 1 0 • a = L2 (fstA F a) := Prod.ext (one_mul _) (zero_mul _)
      rw [TensorProduct.smul_tmul', h1]
      rfl
    | add x y hx hy => rw [smul_add, hx, hy, map_add, map_add]
  ext i j
  have h := congrFun (congrFun hu i) j
  simp only [Matrix.map_apply, Matrix.zero_apply] at h
  rw [Matrix.smul_apply, key, h, map_zero, Matrix.zero_apply]
