-- Prove2me | solution 2 for GlobalTheory.InvSys.exists_nsmul_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:29:10.667438+00:00
-- url     : https://prove2.me/submissions/e5a71711-a51a-4060-9b98-5af35f0bf118

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleInverseSystemLatticeMaps
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
open GlobalTheory GlobalTheory.InvSys
theorem _root_.solution {M κ : Type} [AddCommGroup M] (b : Module.Basis κ ℤ M) (f : M →ₗ[ℤ] M) (n : ℕ)
    (hb : ∀ i, ∃ z, f (b i) = n • z) (x : M) : ∃ z, f x = n • z := by
  choose z hz using hb
  have hx : x ∈ Submodule.span ℤ (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨z i, hz i⟩
  | zero => exact ⟨0, by simp⟩
  | add y w _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨c, hc⟩ := h2
    exact ⟨a + c, by rw [map_add, ha, hc, smul_add]⟩
  | smul r y _ h1 =>
    obtain ⟨a, ha⟩ := h1
    exact ⟨r • a, by rw [map_smul, ha, smul_comm]⟩
