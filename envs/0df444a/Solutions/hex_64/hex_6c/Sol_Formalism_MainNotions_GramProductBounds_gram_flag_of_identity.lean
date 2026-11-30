-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.gram_flag_of_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:51.334772+00:00
-- url     : https://prove2.me/submissions/4f3b0511-bcaf-40fd-bad8-0ae4ce4e62c1

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Theorems.hex_f4.hex_2a.Thm_Formalism_MainNotions_GramProductBounds_two_le_b
import Theorems.hex_d1.hex_a1.Thm_Formalism_MainNotions_GramProductBounds_T_le_of_hyp
import Theorems.hex_48.hex_dd.Thm_Formalism_MainNotions_GramProductBounds_gram_product_le_height_bound_two
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8f.hex_07.Thm_Formalism_MainNotions_GramProductBounds_gram_product_equiv_invariant
import Theorems.hex_1f.hex_f6.Thm_Formalism_MainNotions_GramProductBounds_one_le_generic_gram_value
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution (hI : LatticeIdentityGeneric) (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
    {C' Cl Cg cb Cu cT CT C0 A C : ℝ} (hC : 3 + 2 * |CT| ≤ C) :
    GenericTermDetProductBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro hH F0 he hz0 Λ hΛr Z _ F' hT' hgen hZE
  have hid := hI D large₂ u u' C' Cl Cg cb Cu cT CT C0 A hH F0 he hz0 Λ hΛr F' hT' hgen
  have hone := one_le_generic_gram_value D large₂ u u' hH F0 he hz0 Λ hΛr F' hT' hgen
  have hZ : localGramProduct D u u' Z = localGramProduct D u u' (ZhatL (lf D F0) F') := gram_product_equiv_invariant D u u' hZE
  have hSt : Cnt.Stand D u u' := hH.2.1
  have h3 : (3 : ℝ) ≤ ((Tu D u : ℕ) : ℝ) := by exact_mod_cast hSt.2.2.2.1
  refine ⟨hid.trans hZ.symm, ?_, gram_product_le_height_bound_two D u u' Z (two_le_b large₂.sc) (by linarith) (T_le_of_hyp hH u)
    (T_le_of_hyp hH u') hSt.1 hC⟩
  rw [hZ, ← hid]
  exact hone
end Formalism.MainNotions.GramProductBounds
