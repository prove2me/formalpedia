-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.leafTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:21:26.788+00:00
-- url     : https://prove2.me/submissions/0693bdfc-ddf2-4fc5-b441-e2e879a486f4

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
import Theorems.hex_e1.hex_5e.Thm_Formalism_IndefR_Obj_SlopeGeometry_pp_add_jp
import Theorems.hex_11.hex_0a.Thm_Formalism_IndefR_Obj_SlopeGeometry_elocOf_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.L2.Pj IxMeans IxMeans.MeansTie IxMeans.MeansTie2
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat) (hd : NeZero D.host.d)
  {Q : Par D} (Γ : GeoIn Q (faceLiftPage R F I J hd)) (r4 : ℝ)
variable (i : Fin D.R.m)
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution : LeafTie (packGeo _ Γ.S i (Γ.El i) (Γ.B i) r4 (Real.log (Γ.mass i)))
    (lvOf D (faceLiftPage R F I J hd) i (Real.log (Γ.mass i)) (elocOf _ Γ.S i (Γ.El i))) (pgOf R F I (geoJ R F I J hd Γ r4) hd i) where
  hbigp := fun _ => by
    show pp D i = D.R.r - jp D i
    have := pp_add_jp D i
    omega
  hA := by
    show ((D.R.k - 2 : ℕ) : ℝ) + 2 = (D.R.k : ℝ)
    have := D.R.m_add_three_le_k
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  heloc := fun q hq => elocOf_nonempty _ Γ.S i (Γ.El i) hq
  heloc0 := fun q hq => by
    show elocOf _ Γ.S i (Γ.El i) q = ∅
    unfold elocOf
    rw [dif_neg hq]
  hlevel := Msh_pos _
end Formalism.IndefR.Obj.SlopeGeometry
