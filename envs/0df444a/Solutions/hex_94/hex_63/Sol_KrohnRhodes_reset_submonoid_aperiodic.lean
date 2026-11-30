-- Prove2me | solution 1 for KrohnRhodes.reset_submonoid_aperiodic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:05:18.811872+00:00
-- url     : https://prove2.me/submissions/d1b6baa0-324a-49ee-b97f-596dd4f7ed27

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
public import Theorems.hex_05.hex_5a.Thm_KrohnRhodes_mem_reset_submonoid
public import Theorems.hex_33.hex_7f.Thm_KrohnRhodes_isAperiodicElem_of_id_or_const


set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution (Q : Type) :
    ∀ a : ↥(resetSubmonoid Q), IsAperiodicElem a := by
  intro a b hab
  exact isAperiodicElem_of_id_or_const (resetSubmonoid Q)
    (fun t ht => (mem_reset_submonoid Q t).mp ht) a b ⟨hab.1, hab.2⟩
end KrohnRhodes
