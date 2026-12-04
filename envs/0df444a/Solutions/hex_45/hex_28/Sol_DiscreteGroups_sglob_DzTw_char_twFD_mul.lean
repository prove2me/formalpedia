-- Prove2me | solution 1 for DiscreteGroups.sglob.DzTw.char_twFD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:51.568562+00:00
-- url     : https://prove2.me/submissions/cd13643f-b3fb-42f0-9a50-16e1e98ee1b6

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Theorems.hex_a7.hex_c0.Thm_DiscreteGroups_sglob_DzTw_character_twFD
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.GLq GlobalTheory.SmGL CategoryTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace DiscreteGroups.sglob.DzTw
theorem _root_.solution (τ : FDRep ℂ (Gn g n)) (χ₀ : (ZMod g)ˣ →* ℂˣ) (x : Gn g n) :
    (twFD τ χ₀).character x * (twFD τ χ₀).character x⁻¹ = τ.character x * τ.character x⁻¹ := by
  have hu : ((χ₀ (Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ) * ((χ₀ (Matrix.GeneralLinearGroup.det x⁻¹) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
  rw [character_twFD, character_twFD]
  calc _ = (((χ₀ (Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ) * ((χ₀ (Matrix.GeneralLinearGroup.det x⁻¹) : ℂˣ) : ℂ)) *
        (τ.character x * τ.character x⁻¹) := by ring
    _ = _ := by rw [hu, one_mul]
end DiscreteGroups.sglob.DzTw
