-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.conjInv_trGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:00:46.354742+00:00
-- url     : https://prove2.me/submissions/34e8bb11-9bf8-4750-bb05-ead6a77c9a25

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_2c.hex_e4.Thm_GlobalTheory_GelfandKazhdan_trGL_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution {n : ℕ} (T : SB (GL (Fin (n + 1)) k) →ₗ[ℂ] ℂ) (hT : TrInv T) (g : GL (Fin (n + 1)) k)
    (hg : ConjInv T g⁻¹) : ConjInv T (trGL g) := by
  have hg' := (conjInv_iff T g⁻¹).1 hg
  rw [conjInv_iff]
  intro φ
  have hpull : ∀ χ : SB (GL (Fin (n + 1)) k), T (pull trHomeo χ) = T χ := fun χ =>
    hT χ (pull trHomeo χ) fun x y hy => by
      have : y = trGL x := Units.ext hy
      rw [this]
      rfl
  have e : pull trHomeo (pull (conjHomeo (trGL g)) φ) = pull (conjHomeo g⁻¹) (pull trHomeo φ) := by
    refine Subtype.ext (funext fun x => ?_)
    show φ.1 (trGL g * trGL x * (trGL g)⁻¹) = φ.1 (trGL (g⁻¹ * x * g⁻¹⁻¹))
    rw [trGL_mul, trGL_mul, inv_inv, ← trGL_inv, mul_assoc]
  rw [← hpull (pull (conjHomeo (trGL g)) φ), e, hg', hpull]
end PositivityTheory.PfBern.ThmA
