-- Prove2me | solution 1 for divTowerWreath_of_sgDiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T03:59:00.6924+00:00
-- url     : https://prove2.me/submissions/ae7106a0-795c-4c20-b058-bb5e51a65561

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Mathlib
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_74.hex_61.Def_KrohnRhodes_Foundations_Cayley
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Theorems.hex_0b.hex_29.Thm_divTowerWreath_cons
public import Theorems.hex_19.hex_51.Thm_KrohnRhodes_sgDiv_trans


set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.style.show false
set_option linter.unusedSectionVars false
universe u
open Green
theorem _root_.solution {S T : Type u} [Monoid S] [Finite S]
    [Monoid T] [Finite T] (h : SgDiv S T) :
    ∀ {factors : List KRFactor.{u}}, DivTowerWreath T factors →
      DivTowerWreath S factors := by
  intro factors
  cases factors with
  | nil =>
      intro hT
      rw [divTowerWreath_nil] at hT ⊢
      exact KrohnRhodes.sgDiv_trans h hT
  | cons F rest =>
      intro hT
      rw [divTowerWreath_cons] at hT ⊢
      obtain ⟨B, mB, fB, Y, fY, aY, hBrest, hTw⟩ := hT
      exact ⟨B, mB, fB, Y, fY, aY, hBrest,
        KrohnRhodes.sgDiv_trans h hTw⟩
