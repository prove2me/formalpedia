-- Prove2me | solution 1 for GlobalTheory.LeviHC.FactorMod.comm_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:52.585449+00:00
-- url     : https://prove2.me/submissions/3e7ec90a-8ebe-4f15-8ea1-dc09a66092cd

import Mathlib
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFinite
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LeviHC
open Formalism.REAL (GlRel qdet)
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.FactorMod
variable {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.LeviHC.FactorMod
theorem _root_.solution {s : Set (Module.End ℂ M)} {f b : Module.End ℂ M} (hb : b ∈ Algebra.adjoin ℂ s)
    (h : ∀ g ∈ s, Commute f g) : Commute f b := by
  have hle : Algebra.adjoin ℂ s ≤ Subalgebra.centralizer ℂ {f} :=
    Algebra.adjoin_le fun g hg => (Subalgebra.mem_centralizer_iff ℂ).2 fun y hy => by
      rw [Set.mem_singleton_iff.1 hy]; exact (h g hg)
  exact (((Subalgebra.mem_centralizer_iff ℂ).1 (hle hb)) f rfl)
end GlobalTheory.LeviHC.FactorMod
