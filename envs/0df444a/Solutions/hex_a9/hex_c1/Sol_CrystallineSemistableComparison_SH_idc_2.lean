-- Prove2me | solution 2 for CrystallineSemistableComparison.SH.idc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:24:28.903704+00:00
-- url     : https://prove2.me/submissions/021a6b20-74c4-4897-8ed4-6e165a83c9e9

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
variable {k₁ k₂ k₃ k₄ : Type} [CommRing k₁] [CommRing k₂] [CommRing k₃] [CommRing k₄] {κ₁ : O →+* k₁} {κ₂ : O →+* k₂} {κ₃ : O →+* k₃}
  {κ₄ : O →+* k₄}
theorem solution {Λ S : Type} [CommRing Λ] [CommRing S] (c : Λ →+* S) (a : Λ) : RingHom.id S (c a) = c (RingHom.id Λ a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
