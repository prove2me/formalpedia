-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.sum_of_sv_flat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:48.51471+00:00
-- url     : https://prove2.me/submissions/fd64a224-b4fc-478d-945f-744861b328e8

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_bc.hex_06.Thm_GlobalTheory_ThetaTrace_sv_sum
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_ThetaTraceBC_gs_inj_of_flat
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
theorem solution {k : ℤ} {T : Over S} {n : ℕ} {a : LB.Sec (LPow A L.L k T)} {F : Fin n → LB.Sec (LPow A L.L k T)}
    {Z : Scheme.{0}} (π : Z ⟶ (T ⊗ A).left) [Flat π] [Surjective π]
    (h : ∀ z J, Good L.L z J → sv A L a π z J = ∑ i, sv A L (F i) π z J) (j) :
    a.f j = ∑ i, (F i).f j := by
  let b : LB.Sec (LPow A L.L k T) := SecM.toSec A (∑ i, SecM.ofSec A (F i))
  have hb : ∀ j, b.f j = ∑ i, (F i).f j := fun j => by
    show (∑ i, SecM.ofSec A (F i) : SecM A L.L k T).1 j = _
    rw [Submodule.coe_sum, Finset.sum_apply]; rfl
  rw [← hb]
  refine fn_ext fun y hy => ?_
  obtain ⟨z, rfl⟩ := π.surjective y
  obtain ⟨J, hJ, e⟩ := exists_good L.L L.isLB z (fun _ : Fin 1 => π ≫ (snd T A).left) j
    (fun a b _ => congrArg j (Subsingleton.elim _ _)) (fun a => Set.mem_iInter.1 hy a)
  refine gs_inj_of_flat π z _ hy ?_
  exact (sval_of (L := L.L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => k) a π z J j e).symm.trans
    (((h z J hJ).trans (sv_sum hb _ z hJ).symm).trans
      (sval_of (L := L.L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => k) b π z J j e))
