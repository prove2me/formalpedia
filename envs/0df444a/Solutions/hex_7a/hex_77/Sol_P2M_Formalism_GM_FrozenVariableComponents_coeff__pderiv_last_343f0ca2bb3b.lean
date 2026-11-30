-- Prove2me | solution 1 for P2M_Formalism_GM_FrozenVariableComponents_coeff__pderiv_last_343f0ca2bb3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:38:06.978673+00:00
-- url     : https://prove2.me/submissions/0bfb6b13-e8e2-4685-8b34-9d217c782680

import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_7b.hex_b2.Thm_P2M_Formalism_GM_FrozenVariableComponents_coeff__monomial_8358895534d9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
section
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
section Parts
variable {N r : ℕ}
private theorem llPart_tsub (m m' : Fin (N + 1) × Fin r →₀ ℕ) : llPart (m - m') = llPart m - llPart m' := by
  ext x
  simp
private theorem etaPart_tsub (m m' : Fin (N + 1) × Fin r →₀ ℕ) :
    etaPart (m - m') = etaPart m - etaPart m' := by
  ext c
  simp
private theorem llPart_single_last (c : Fin r) (k : ℕ) :
    llPart (Finsupp.single (Fin.last N, c) k) = 0 := by
  ext ⟨i', c'⟩
  simp
private theorem etaPart_single_last (c : Fin r) (k : ℕ) :
    etaPart (Finsupp.single (Fin.last N, c) k) = Finsupp.single c k := by
  ext c'
  simp [Finsupp.single_apply]
end Parts
section Coeff
variable {K : Type*} [CommRing K] {N r : ℕ}
end Coeff
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
section Coeff2
variable {K : Type*} [CommRing K] {N r : ℕ}
end Coeff2
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset Formalism.GM.M
section Gl
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
variable [NeZero r]
end Gl
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset Formalism.GM.M
section Ops
variable {K : Type*} [CommRing K] {σ : Type*}
end Ops
section Rest
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
variable [NeZero r]
end Rest
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset Formalism.GM.M
section Freeze
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
end Freeze
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset Formalism.GM.M
section Base
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
variable [NeZero r]
end Base
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset Formalism.GM.M
section Pol
variable {K : Type*} [CommRing K]
end Pol
section Pol2
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
end Pol2
end Formalism.GM.FrozenVariableComponents
namespace Formalism.GM
open MvPolynomial Finset Formalism.GM.M Formalism.GM.FrozenVariableComponents
end Formalism.GM
end

set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
variable {K : Type*} [CommRing K] {N r : ℕ}
namespace Formalism.GM.FrozenVariableComponents
theorem _root_.solution (b : Fin r →₀ ℕ) (c : Fin r) (G : MvPolynomial (Fin (N + 1) × Fin r) K) :
    coeffη b (pderiv (Fin.last N, c) G) = ((b c + 1 : ℕ) : K) • coeffη (b + Finsupp.single c 1) G := by
  refine MvPolynomial.induction_on' G (fun n a => ?_) (fun p q hp hq => ?_)
  · rw [pderiv_monomial, coeffη_monomial, coeffη_monomial, etaPart_tsub, etaPart_single_last,
      llPart_tsub, llPart_single_last, tsub_zero]
    by_cases h1 : etaPart n = b + Finsupp.single c 1
    · have hc : n (Fin.last N, c) = b c + 1 := by
        have := DFunLike.congr_fun h1 c
        simpa using this
      rw [if_pos h1, if_pos (show etaPart n - Finsupp.single c 1 = b by rw [h1, add_tsub_cancel_right]),
        smul_monomial, hc, smul_eq_mul, mul_comm]
    · rw [if_neg h1, smul_zero]
      split_ifs with h2
      · by_cases h3 : n (Fin.last N, c) = 0
        · simp [h3]
        · exfalso
          apply h1
          have hle : Finsupp.single c 1 ≤ etaPart n := by
            rw [Finsupp.single_le_iff, etaPart_apply]
            omega
          rw [← h2, tsub_add_cancel_of_le hle]
      · rfl
  · simp only [map_add, smul_add, hp, hq]
end Formalism.GM.FrozenVariableComponents
