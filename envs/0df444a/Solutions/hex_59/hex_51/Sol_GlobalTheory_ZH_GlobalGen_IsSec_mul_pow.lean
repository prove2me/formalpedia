-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.IsSec.mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:39.217867+00:00
-- url     : https://prove2.me/submissions/906657a2-21fa-4bed-908c-5923ab3d54cf

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}
namespace GlobalTheory.ZH.GlobalGen
namespace IsSec
theorem _root_.solution {a : ℕ} {g : J → Ω} (h : IsSec EE t a g) (b : ℕ) (y : Γ) :
    IsSec EE t (a + b) fun j => g j * t y ^ b := by
  intro z x hx
  have e : (fun j => g j * t y ^ b / t x ^ (a + b)) =
      (⟨t y / t x, hx.2 y⟩ ^ b : M.O z) • fun j => g j / t x ^ a := by
    funext j
    have := hx.1
    simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow, div_pow]
    field_simp
    ring
  rw [e]
  exact Submodule.smul_mem _ _ (h z x hx)
end IsSec
end GlobalTheory.ZH.GlobalGen
