-- Prove2me | solution 1 for KrohnRhodes.group_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:07:04.090686+00:00
-- url     : https://prove2.me/submissions/317be14b-6cf9-41c6-99da-6406a1bcf297

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Mathlib
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Definitions.hex_d6.hex_e7.Def_KrohnRhodes_PrimeDecomposition
public import Theorems.hex_f0.hex_36.Thm_KrohnRhodes_sgdiv_of_covering
public import Theorems.hex_a2.hex_81.Thm_KrohnRhodes_cover_act_group
public import Theorems.hex_dd.hex_82.Thm_KrohnRhodes_cover_const_group
public import Theorems.hex_e6.hex_51.Thm_KrohnRhodes_constEnd_mul
public import Theorems.hex_cd.hex_cf.Thm_KrohnRhodes_krasnerKaloujnine_hom_left
attribute [local simp] KrohnRhodes.constEnd_mul
attribute [local simp] KrohnRhodes.krasnerKaloujnine_hom_left



set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution {G Q : Type} [Group G] (act : G →* Function.End Q) :
    SgDiv ↥(closureMonoid act) (WreathProduct ↥(resetSubmonoid Q) G G) := by
  -- The decoding `groupProj` is surjective: `φ (q, 1) = act 1 q = q`.
  have hφ : Function.Surjective (groupProj act) := fun q =>
    ⟨(q, 1), by simp only [groupProj, map_one]; rfl⟩
  -- Division from covering at the DEFINING generating set of the closure
  -- (`closureMonoid act` is literally the closure of `range act ∪ range constEnd`,
  -- so the generation hypothesis is `rfl`):
  refine sgdiv_of_covering hφ
    (Set.range (⇑act) ∪ Set.range (constEnd : Q → Function.End Q))
    (closureMonoid act) rfl ?_
  rintro t (⟨g, rfl⟩ | ⟨x, rfl⟩)
  · -- Group translations: family 1.
    exact cover_act_group act g
  · -- Constants: family 2.
    exact cover_const_group act x
end KrohnRhodes
