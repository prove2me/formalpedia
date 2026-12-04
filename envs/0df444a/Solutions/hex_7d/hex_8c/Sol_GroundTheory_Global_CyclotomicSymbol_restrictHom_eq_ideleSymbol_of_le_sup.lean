-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.restrictHom_eq_ideleSymbol_of_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:22.615489+00:00
-- url     : https://prove2.me/submissions/641d6581-9688-4831-99ea-ce468f6bd996

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Theorems.hex_20.hex_c6.Thm_GroundTheory_Global_CyclotomicSymbol_exists_le_sup_rootsOfUnityField
import Theorems.hex_12.hex_ea.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycRestrict
import Theorems.hex_ad.hex_65.Thm_GroundTheory_Global_CyclotomicSymbol_isScalarTower_of_le
import Theorems.hex_dc.hex_0e.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycSymbol_iff
import Theorems.hex_1d.hex_7a.Thm_GroundTheory_Global_CyclotomicSymbol_layerSymbol_mk
import Theorems.hex_fb.hex_7c.Thm_GroundTheory_Global_CyclotomicSymbol_restrictHom_eq_ideleSymbol
import Theorems.hex_5b.hex_3b.Thm_GroundTheory_Global_restrictNormal_ideleSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
variable [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (hL : L.1 ≤ K.1 ⊔ maxCyclotomic)
    (g : K.1.fixingSubgroup) (x : IdeleGroup K.1)
    (hg : cycRestrict (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) = cycSymbol K (IdeleClassGroup.mk K.1 x)) :
    restrictHom (E := L) g = ideleSymbol K.1 L.1 x := by
  obtain ⟨m, hm⟩ := exists_le_sup_rootsOfUnityField K L hL
  have : Fact (L ≤ compositum K (layer m)) := ⟨hm⟩
  have := isScalarTower_of_le K L (compositum K (layer m))
  have h1 : ((g : ℚ̄ ≃ₐ[ℚ] ℚ̄)).restrictNormal (rootsOfUnityField m) =
      ideleSymbol ℚ (rootsOfUnityField m) (ideleNorm ℚ K.1 x) := by
    have h := agreesOn_cycRestrict m (g : ℚ̄ ≃ₐ[ℚ] ℚ̄)
    rw [hg, agreesOn_cycSymbol_iff, layerSymbol_mk] at h
    exact h
  have hE := restrictHom_eq_ideleSymbol K (layer m) g x h1
  rw [← restrictNormal_ideleSymbol L.1 (compositum K (layer m)).1, ← hE]
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  exact (congrArg Subtype.val
    (AlgEquiv.restrictNormal_commutes (restrictHom (E := compositum K (layer m)) g) L.1 y)).symm
end GroundTheory.Global.CyclotomicSymbol
