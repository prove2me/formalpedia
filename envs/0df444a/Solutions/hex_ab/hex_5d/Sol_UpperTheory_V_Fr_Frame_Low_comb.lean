-- Prove2me | solution 1 for UpperTheory.V.Fr.Frame.Low.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:25.152665+00:00
-- url     : https://prove2.me/submissions/79eed2df-29e3-464b-82c0-edec7e4ec14e

import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
open UpperTheory.V.Fr.Frame
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (F : Frame l k) (Q : Type) [CommRing Q] [Algebra k Q]
variable {F Q} {Q' : Type} [CommRing Q'] [Algebra k Q'] {y a : F.G0 → Q}
namespace UpperTheory.V.Fr.Frame
namespace Low
theorem _root_.solution (h : F.Low Q y a) (t : Q) {b : F.G0 → Q} (hb : b ∈ F.strS Q) :
    F.Low Q (fun g => t * y g) (fun g => t ^ 2 * a g + b g) where
  lcy := h.lcy.comp (t * ·)
  lca := (h.lca.comp (t ^ 2 * ·)).add hb.1
  muly g g' := by simp only [h.muly, Algebra.smul_def]; ring
  mula g g' := by simp only [h.mula, hb.2.1 g g', Algebra.smul_def]; ring
  pol g := by simp only [h.pol, hb.2.2.1 g]
  nor := congrArg (t * ·) h.nor
  loc v := by
    obtain ⟨α, β, γ, H⟩ := h.loc v
    obtain ⟨δ, H'⟩ := hb.2.2.2 v
    refine ⟨t * α, t * β, t ^ 2 * γ + δ, fun s => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H s
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp only [Algebra.smul_def]; ring
    · rw [h2]; simp only [Algebra.smul_def]; ring
    · rw [h3, H' s]; simp only [Algebra.smul_def]; ring
end Low
end UpperTheory.V.Fr.Frame
