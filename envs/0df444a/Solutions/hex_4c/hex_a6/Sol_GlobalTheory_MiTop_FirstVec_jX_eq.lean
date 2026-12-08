-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.jX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:14:24.472234+00:00
-- url     : https://prove2.me/submissions/9c03a544-cb69-4d80-a431-981f37dc9628

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_1c.hex_7b.Thm_GlobalTheory_MiTop_FirstVec_flag_act
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_MiTop_FirstVec_exists_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
variable {d : HypDec S S₀ ρ} {d' : HypDec S S₁ ρ} {z : Fin S₀.rank → D.host.E} {z' : Fin S₁.rank → D.host.E}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (hz : z ≠ 0) (hZ : d.j0 *ᵥ ratV z = d'.j0 *ᵥ ratV z') (hN : flagN d = flagN d') :
    d.jX = d'.jX ⬝ (d'.pX ⬝ d.jX) := by
  ext r i
  obtain ⟨n, hn, -, h2⟩ := exists_transl d hz (Pi.single i 1)
  obtain ⟨β, hβ⟩ := (flag_act d' (ratV z') (hN ▸ hn)).2
  rw [← hZ, h2, add_right_inj] at hβ
  have e : d'.jX *ᵥ (d'.pX *ᵥ (d.jX *ᵥ Pi.single i 1)) = d.jX *ᵥ Pi.single i 1 := by
    rw [hβ, Matrix.mulVec_mulVec β, d'.pX_jX, Matrix.one_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact (congrFun e r).symm
end GlobalTheory.MiTop.FirstVec
