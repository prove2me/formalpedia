-- Prove2me | solution 1 for GlobalTheory.GLp.Model.lift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:58.59418+00:00
-- url     : https://prove2.me/submissions/8b77ea0f-d2bf-48d0-9626-783defd423ab

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_GLp_Model_red_surjective
import Theorems.hex_af.hex_84.Thm_GlobalTheory_GLp_Model_lift_red
import Theorems.hex_ec.hex_6d.Thm_GlobalTheory_GLp_Model_padicIntGL_smul_mem_principalCongruenceFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Model
open Polynomial GlobalTheory.GLq GlobalTheory.GLp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GLp.Model
theorem _root_.solution (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) {v : V} (hv : v ∈ fixK1 π) (x y : Gn g n) :
    π (lift g n (x * y)) v = π (lift g n x) (π (lift g n y) v) := by
  obtain ⟨k, rfl⟩ := red_surjective n x
  obtain ⟨m, rfl⟩ := red_surjective n y
  rw [← map_mul, lift_red π hv, lift_red π hv, lift_red π (padicIntGL_smul_mem_principalCongruenceFixed π hv m), map_mul, map_mul,
    Module.End.mul_apply]
end GlobalTheory.GLp.Model
