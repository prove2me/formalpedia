-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.unipAdele_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:50.153987+00:00
-- url     : https://prove2.me/submissions/2bd4f2d2-4fa6-4258-9bcd-cb30a27a8ea0

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Theorems.hex_0c.hex_e3.Thm_GroundTheory_Automorphic_GL2Classical_unipMatrix_apply
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (x : 𝔸[ℚ]) :
    unipAdele x = realEmb (unipReal (RationalIdeles.realEquiv x.1)) * finEmb ℚ 2 (unipFin x.2) := by
  apply (prodEquiv ℚ 2).injective
  rw [map_mul, prodEquiv_realEmb, prodEquiv_finEmb, Prod.mk_mul_mk, mul_one, one_mul]
  refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) (Units.ext (Matrix.ext fun a b => ?_))
  · rw [prodEquiv_apply_fst]
    change (unipMatrix (n := 2) (r := 1) (fun _ => x) a b).1 =
      RationalIdeles.realEquiv.symm (unipMatrix (n := 2) (r := 1)
        (fun _ => RationalIdeles.realEquiv x.1) a b)
    rw [unipMatrix_apply, unipMatrix_apply]
    split_ifs
    · exact (RationalIdeles.realEquiv.symm_apply_apply _).symm
    · exact (map_one RationalIdeles.realEquiv.symm).symm
    · exact (map_zero RationalIdeles.realEquiv.symm).symm
  · rw [prodEquiv_apply_snd]
    change (unipMatrix (n := 2) (r := 1) (fun _ => x) a b).2 =
      unipMatrix (n := 2) (r := 1) (fun _ => x.2) a b
    rw [unipMatrix_apply, unipMatrix_apply]
    split_ifs <;> rfl
end GroundTheory.Automorphic.GL2Classical
