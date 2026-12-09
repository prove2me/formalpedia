-- Prove2me | solution 1 for Formalism.L2.Col.twAn_phiQ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:19.128485+00:00
-- url     : https://prove2.me/submissions/79058320-9bdd-490f-866e-ec116fe4963b

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single
import Theorems.hex_0e.hex_e4.Thm_Formalism_L2_Col_frameIndex_framePos
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution (q : ℕ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r c' n' c n : ℕ} (hk' : k₀ ≤ n') (hk : k₀ ≤ n)
    (x : HomE E (n' + c') (n + c)) (h : LocE.PhiQ (P := P) q ξ k₀ r c' n' c n x ≠ 0) (s : Fin (n' + c')) (l : Fin (n + c)) :
    IntAt P (x (Pi.single s 1) l) := by
  unfold LocE.PhiQ at h
  split_ifs at h with hc
  · have h1 := hc.1 (LocE.fPos k₀ c n l.1) (LocE.fPos k₀ c' n' s.1) (framePos_lt hk l.2) (framePos_lt hk' s.2)
    unfold LocE.entB at h1
    rw [frameIndex_framePos hk l.2, frameIndex_framePos hk' s.2, basisVec_eq_single s.2] at h1
    unfold Loc.atN at h1
    rw [dif_pos l.2] at h1
    have e0 : ∀ (N : ℕ) (p : ℕ), LocE.scE N (0 : ℕ → ℕ) p = 0 := fun N p => by
      unfold LocE.scE
      split_ifs <;> rfl
    rw [e0, e0, sub_self, zpow_zero, mul_one] at h1
    exact h1
  · exact absurd rfl h
end Formalism.L2.Col
