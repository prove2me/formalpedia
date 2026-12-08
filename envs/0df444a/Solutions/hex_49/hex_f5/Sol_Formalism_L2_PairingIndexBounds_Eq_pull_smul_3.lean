-- Prove2me | solution 3 for Formalism.L2.PairingIndexBounds.Eq.pull_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:56.239678+00:00
-- url     : https://prove2.me/submissions/ad179336-9598-4de3-be3c-c3f7f1fe7275

import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
theorem solution (T : TaylorLogMetric.Tor D) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (c : ℂ) (G : TaylorLogMetric.VC D N N' → ℂ) :
    TaylorLogMetric.pull D T γ γ' (c • G) = c • TaylorLogMetric.pull D T γ γ' G := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold TaylorLogMetric.pull; first | rfl | omega | ring | norm_num | simp_all | grind)
