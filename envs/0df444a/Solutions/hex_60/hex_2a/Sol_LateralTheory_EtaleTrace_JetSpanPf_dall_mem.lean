-- Prove2me | solution 1 for LateralTheory.EtaleTrace.JetSpanPf.dall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:52:38.477972+00:00
-- url     : https://prove2.me/submissions/e2afbd80-672c-455c-afec-77b262cedf4c

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
import Theorems.hex_32.hex_56.Thm_LateralTheory_EtaleTrace_JetSpanPf_dpoly_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.JetSpanPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]
namespace LateralTheory.EtaleTrace.JetSpanPf
theorem _root_.solution {n : ℕ} (v : Fin n → K) (i : Fin n) (hi : v i = 1)
    (hz : ∀ z : K, ∃ f g : MvPolynomial (Fin n) k, z = aeval v g / aeval v f) (z : K) :
    KaehlerDifferential.D k K z ∈ T v := by
  obtain ⟨f, g, hfg⟩ := hz z
  by_cases h : aeval v f = 0
  · rw [hfg, h, div_zero, map_zero]; exact Submodule.zero_mem _
  · have hg : aeval v g = z * aeval v f := by rw [hfg, div_mul_cancel₀ _ h]
    have key := congrArg (KaehlerDifferential.D k K) hg
    rw [Derivation.leibniz] at key

    have : KaehlerDifferential.D k K z =
        (aeval v f)⁻¹ • (KaehlerDifferential.D k K (aeval v g) - z • KaehlerDifferential.D k K (aeval v f)) := by
      rw [key, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (dpoly_mem v i hi g)
      (Submodule.smul_mem _ _ (dpoly_mem v i hi f)))
end LateralTheory.EtaleTrace.JetSpanPf
