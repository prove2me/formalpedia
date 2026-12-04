-- Prove2me | solution 1 for Formalism.L2.Col.hxG_toGLb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:54.074631+00:00
-- url     : https://prove2.me/submissions/8095be59-5269-4bb8-a650-554ab36b40ff

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Theorems.hex_10.hex_7d.Thm_Formalism_L2_Col_hxm_crd_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}
namespace Formalism.L2.Col
theorem _root_.solution (γ : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D 0 (Nat.zero_le _))) :
    Formalism.L2.Herm.toGLb ((D.sp.X 0).frame.reindex (finCongr D.sp.rank0)) (hxG 0 (Nat.zero_le _) γ).1 =
      Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level D.R).symm _ γ.1 := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show LinearMap.toMatrixAlgEquiv ((D.sp.X 0).frame.reindex (finCongr D.sp.rank0))
    (((hxG 0 (Nat.zero_le _) γ).1 : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) : (D.sp.X 0).V →ₗ[D.host.E] (D.sp.X 0).V) a b =
      γ.1.1 (finCongr (Formalism.L2.Forms.rank_eq_first_level D.R) a) (finCongr (Formalism.L2.Forms.rank_eq_first_level D.R) b)
  rw [LinearMap.toMatrixAlgEquiv_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
  have h1 : ∀ x : (D.sp.X 0).V, (D.sp.X 0).frame.repr x ((finCongr D.sp.rank0).symm a) =
      CF.crdN D 0 (Nat.zero_le _) x (finCongr (Formalism.L2.Forms.rank_eq_first_level D.R) a) := fun x => rfl
  refine Eq.trans (h1 _) (Eq.trans (congrFun (hxG_crd 0 (Nat.zero_le _) γ ((D.sp.X 0).frame ((finCongr D.sp.rank0).symm b)))
    (finCongr (Formalism.L2.Forms.rank_eq_first_level D.R) a)) ?_)
  rw [hxm_crd_frame, Matrix.mulVec_single_one]
  rfl
end Formalism.L2.Col
