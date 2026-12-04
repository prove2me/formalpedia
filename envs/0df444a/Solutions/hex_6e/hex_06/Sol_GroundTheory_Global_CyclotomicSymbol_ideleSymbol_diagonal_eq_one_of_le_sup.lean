-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:36:34.836676+00:00
-- url     : https://prove2.me/submissions/4f5b9cfa-4c11-4892-b0e1-5779d9bebeab

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Theorems.hex_20.hex_c6.Thm_GroundTheory_Global_CyclotomicSymbol_exists_le_sup_rootsOfUnityField
import Theorems.hex_ad.hex_65.Thm_GroundTheory_Global_CyclotomicSymbol_isScalarTower_of_le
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
theorem _root_.solution (hL : L.1 ≤ K.1 ⊔ maxCyclotomic) (a : K.1ˣ) :
    ideleSymbol K.1 L.1 (diagonal K.1 a) = 1 := by
  obtain ⟨m, hm⟩ := exists_le_sup_rootsOfUnityField K L hL
  have : Fact (L ≤ compositum K (layer m)) := ⟨hm⟩
  have := isScalarTower_of_le K L (compositum K (layer m))
  have h1 : ((1 : K.1.fixingSubgroup) : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal (rootsOfUnityField m) =
      ideleSymbol ℚ (rootsOfUnityField m) (ideleNorm ℚ K.1 (diagonal K.1 a)) := by
    rw [ideleNorm_diagonal, range_diagonal_le_ker_layer m ⟨_, rfl⟩]
    exact map_one (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚ̄) (rootsOfUnityField m))
  have hE := restrictHom_eq_ideleSymbol K (layer m) 1 (diagonal K.1 a) h1
  rw [map_one] at hE
  rw [← restrictNormal_ideleSymbol L.1 (compositum K (layer m)).1, ← hE]
  exact map_one (AlgEquiv.restrictNormalHom (F := K.1) (K₁ := (compositum K (layer m)).1) L.1)
end GroundTheory.Global.CyclotomicSymbol
