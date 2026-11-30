-- Prove2me | solution 1 for P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:41.715965+00:00
-- url     : https://prove2.me/submissions/e252a63d-8b82-4bac-85fd-9db9b3a1de90

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ) {χ : D.X} {χ' : D'.X}
    (hc : (D'.c χ').left ≫ Φ = spMap f ≫ (D.c χ).left) {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left)
    {b' : T' ⟶ D'.P.A} {b : T ⟶ D.P.A} (hb : b'.left ≫ Φ = h ≫ b.left) (i : Fin 4) :
    DegPre.gtφT D' T' b' χ' i ≫ Φ = h ≫ DegPre.gtφT D T b χ i := by
  have hh : T'.hom ≫ spMap f = h ≫ T.hom := by
    rw [← Over.w b, ← Category.assoc, ← hb, Category.assoc, gp.1.w, ← Category.assoc, Over.w]
  have c₁ : (cP D' T' χ').left ≫ Φ = h ≫ (cP D T χ).left := by
    show (T'.hom ≫ (D'.c χ').left) ≫ Φ = h ≫ T.hom ≫ (D.c χ).left
    rw [Category.assoc, hc, ← Category.assoc, hh, Category.assoc]
  have c₀ : (1 : T' ⟶ D'.P.A).left ≫ Φ = h ≫ (1 : T ⟶ D.P.A).left := by
    show (T'.hom ≫ eSec D'.P.A) ≫ Φ = h ≫ T.hom ≫ eSec D.P.A
    have he : eSec D'.P.A ≫ Φ = spMap f ≫ eSec D.P.A := (cubeMapOf gp).e_comm
    rw [Category.assoc, he, ← Category.assoc, hh, Category.assoc]
  fin_cases i
  exacts [mul_push gp h c₁ hb, c₁, hb, c₀]
end GlobalTheory.ArcSpecialise
