-- Prove2me | solution 1 for Formalism.L2.G.finite_classSet_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:54:44.118382+00:00
-- url     : https://prove2.me/submissions/5f39024f-2984-4605-84b8-16d84774ad00

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_94.hex_cb.Thm_Formalism_L2_G_gram_herm
import Theorems.hex_b1.hex_3f.Thm_Formalism_L2_G_gram_det_unit
import Theorems.hex_31.hex_63.Thm_Formalism_L2_G_sig_conj
import Theorems.hex_ba.hex_4c.Thm_Formalism_L2_G_gram_totDef
import Theorems.hex_22.hex_df.Thm_Formalism_L2_G_finite_classSet_of_finiteIndex
import Theorems.hex_ff.hex_03.Thm_Formalism_UG_Final_ClassSetFiniteL
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.G
theorem _root_.solution (hc : CMData F E) (S : HSpace E) (hs : S.SigOK) (hd : S.IsDefinite)
    (Lb : Submodule (𝓞 E) (Fin S.rank → E)) (hfin : Module.Finite (𝓞 E) Lb)
    (hspan : Submodule.span E (Lb : Set (Fin S.rank → E)) = ⊤)
    (U : Subgroup (GL (Fin S.rank) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) (hU : LevFinIdx hc S Lb U) :
    Finite (ClassSet (Formalism.L2.Herm.UFin hc S) (U.subgroupOf (Formalism.L2.Herm.UAf hc S))) := by
  have hL : Finite (ClassSet (Formalism.L2.Herm.UFin hc S) ((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S))) :=
    Formalism.UG.Final.ClassSetFiniteL F E (Fin S.rank) hc.sig S.gram (sig_conj hc) (gram_herm hc S) (gram_det_unit hc S)
      (gram_totDef hc S hs hd) Lb hfin hspan
  have hle : U.subgroupOf (Formalism.L2.Herm.UAf hc S) ≤ (levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S) :=
    fun x hx => Subgroup.mem_subgroupOf.2 (hU.1 (Subgroup.mem_subgroupOf.1 hx))
  have hq : Finite (((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S)) ⧸
      (U.subgroupOf (Formalism.L2.Herm.UAf hc S)).subgroupOf ((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S))) := by
    have h0 : (U.subgroupOf (Formalism.L2.Herm.UAf hc S)).relIndex
        ((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S)) ≠ 0 := by
      rw [Subgroup.relIndex_subgroupOf (show levelAfL hc.sig S.gram Lb ≤ Formalism.L2.Herm.UAf hc S from inf_le_left)]
      exact hU.2
    have : ((U.subgroupOf (Formalism.L2.Herm.UAf hc S)).subgroupOf
        ((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S))).FiniteIndex := ⟨h0⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  exact @finite_classSet_of_finiteIndex _ _ (Formalism.L2.Herm.UFin hc S)
    ((levelAfL hc.sig S.gram Lb).subgroupOf (Formalism.L2.Herm.UAf hc S)) (U.subgroupOf (Formalism.L2.Herm.UAf hc S)) hle hL hq
end Formalism.L2.G
