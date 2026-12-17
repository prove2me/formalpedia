-- Prove2me | solution 1 for GlobalTheory.Mum.SecEmb.emb_of_traitRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:47:35.297816+00:00
-- url     : https://prove2.me/submissions/d44a2f73-2baa-46d6-b16e-8a0ddd188d43

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendFiniteModif
import Definitions.hex_fd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailFurther
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_29.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothFieldOfConnectedSpace
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitRedCover
import Definitions.hex_0c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEmbHOfClosed
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullSecPull
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibrePt
import Definitions.hex_5b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreThetaEmbeddingOfSections
import Theorems.hex_0b.hex_e0.Thm_GlobalTheory_Mum_SecEmb_Fib_fib
import Theorems.hex_00.hex_cb.Thm_GlobalTheory_Mum_SecEmb_ThetaPt_mem_basicOpen_theta
import Theorems.hex_ad.hex_7a.Thm_GlobalTheory_Mum_SecEmb_mem_embH_of_closed
import Theorems.hex_d5.hex_71.Thm_GlobalTheory_RaisedTransition_j_over
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.SecEmb
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (M : Modif R) (G : Over M.S) [GrpObj G],
    IsSemiAbelian G → ∀ (B L : LB G.left), B.IsLB → L.IsLB → ∀ (N : ℕ) (s : Fin (N + 1) → B.Sec) (θ : L.Sec)
    (Y : Over (Sp (ResidueField R))) [GrpObj Y], Smooth Y.hom → ∀ (j : Y.left ⟶ PSpace R N),
    j ≫ PSpace.str R N = Y.hom ≫ spMap (residue R) → IsImmersion j → ∀ (O : Y.left.Opens), (O : Set Y.left).Nonempty →
    GlobalTheory.Mum.SecEmb.TraitRed M G s θ Y j O → ∃ E : Emb M.π G, E.Theta L := by
  intro R _ _ _ hR M G _ hG B L hB hL N s θ Y _ hY j hj hi O hO hT
  have hH := GlobalTheory.Mum.SecEmb.mem_embH_of_closed R hR M G hG B L hB hL N s θ Y hY j hj hi O hT
  exact ⟨{ N := N
           H := GlobalTheory.Mum.SecEmb.embH s
           H_all := hH
           f := GlobalTheory.Mum.SecEmb.embF (G.hom ≫ M.π) s
           f_over := GlobalTheory.ProjSpace.toProj_str _ _ _
           Y := Y
           smooth := hY
           j := j
           j_over := hj
           imm := hi
           fib := fun Ω _ x κ hx => GlobalTheory.Mum.SecEmb.Fib.fib R hR M G hG B L hB hL N s θ Y hY j hj hi O hT hH Ω x κ hx },
    θ, O, hO, fun g y hy hc hf => GlobalTheory.Mum.SecEmb.ThetaPt.mem_basicOpen_theta R hR M G hG B L hB hL N s θ Y hY j hj hi O hT g y hy hc hf⟩
end GlobalTheory.Mum.SecEmb
