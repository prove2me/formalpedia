-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:36.462342+00:00
-- url     : https://prove2.me/submissions/fd719ef4-8adf-4fb9-b9a7-0a0abd148e07

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_98.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) (Q : LineBundle S y) (c : ℤ) :
    Module.length S (Q.twist (twistSys S y c)).secs = Module.length S (chartRing S y (singleChart hj)) := by
  obtain ⟨f, hf, hline⟩ := secs_line hdim hj Q c
  let φ : chartRing S y (singleChart hj) →ₗ[S] (Q.twist (twistSys S y c)).secs :=
    { toFun := fun a => ⟨(a : K) * f, (hline _).mpr ⟨a, a.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (by simp [add_mul])
      map_smul' := fun s a => Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => Subtype.ext (mul_right_cancel₀ hf (congrArg Subtype.val hab)), fun z => ?_⟩
    obtain ⟨a, ha, hz⟩ := (hline z).mp z.2
    exact ⟨⟨a, ha⟩, Subtype.ext hz.symm⟩
  exact ((LinearEquiv.ofBijective φ hbij).length_eq).symm
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
