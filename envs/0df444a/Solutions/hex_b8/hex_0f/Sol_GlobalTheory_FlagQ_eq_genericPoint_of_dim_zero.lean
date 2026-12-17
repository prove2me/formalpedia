-- Prove2me | solution 1 for GlobalTheory.FlagQ.eq_genericPoint_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:44:58.679754+00:00
-- url     : https://prove2.me/submissions/69ec1ad3-c658-45fb-b5ec-0941b6f9803d

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_4e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHomKeepsRadical
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagQ
namespace GlobalTheory.FlagQ
theorem _root_.solution {F : Type} [Field F] (B : GlobalTheory.ProjVar.Var F) (h : B.dim = 0) (z : B.X) :
    z = genericPoint B.X := by
  have hd : Order.krullDim (TopologicalSpace.IrreducibleCloseds B.X) ≤ 0 := by
    have := B.topologicalKrullDim_eq
    rw [h] at this
    exact this.le
  have hm := Order.krullDim_nonpos_iff_forall_isMax.1 hd
    ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hle := hm (b := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩) (Set.subset_univ _)
  have hz : IsGenericPoint z (Set.univ : Set B.X) := Set.eq_univ_of_univ_subset hle
  exact hz.eq (genericPoint_spec B.X)
end GlobalTheory.FlagQ
