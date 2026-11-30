-- Prove2me | solution 1 for LateralTheory.E.GenPf.Good.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:03:09.328412+00:00
-- url     : https://prove2.me/submissions/16f8dde6-a397-4166-9f2a-622ede86be32

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_ce.hex_20.Thm_LateralTheory_E_GenPf_ann
import Theorems.hex_6d.hex_a2.Thm_LateralTheory_E_GenPf_wd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
namespace Good
theorem _root_.solution (hR : RootPow) {q : ℕ} {j k l : ℤ} (h : j + k = l) {X : Scheme.{0}} {y : Sec (tw q k) X}
    {x : Sec (tw q j) X} {z z' : Sec (tw q l) X} (hg : Good y x z) (hg' : Good y x z') : z = z' := by
  rcases hg with ⟨hy, hz⟩ | ⟨ζ, c, d, hx, hy, hz⟩ <;> rcases hg' with ⟨hy', hz'⟩ | ⟨ξ, c', d', hx', hy', hz'⟩
  · rw [hz, hz']
  · rw [hz, hz', mul_smul, ann k l ξ d' (hy'.symm.trans hy), smul_zero]
  · rw [hz, hz', mul_smul, ann k l ζ d (hy.symm.trans hy'), smul_zero]
  · rw [hz, hz']
    exact wd hR h _ _ _ _ _ _ (hx.symm.trans hx') (hy.symm.trans hy')
end Good
end LateralTheory.E.GenPf
