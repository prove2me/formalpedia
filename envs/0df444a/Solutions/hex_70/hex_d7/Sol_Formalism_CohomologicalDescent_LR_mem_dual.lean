-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.mem_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:08.314962+00:00
-- url     : https://prove2.me/submissions/ea90ebe2-7f41-496b-bfa9-fdf25f5231fb

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Theorems.hex_b8.hex_fe.Thm_Formalism_CohomologicalDescent_LR_deltaAll_le
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_a1.hex_c7.Thm_Formalism_CohomologicalDescent_LR_fock_int
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_a9.hex_65.Thm_Formalism_CohomologicalDescent_LR_hw_norm_pos
import Theorems.hex_7c.hex_de.Thm_Formalism_CohomologicalDescent_LR_mem_MV
import Theorems.hex_0b.hex_a0.Thm_Formalism_CohomologicalDescent_LR_mem_locSpan
import Theorems.hex_2e.hex_e9.Thm_Formalism_CohomologicalDescent_LR_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w)
    (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) (hx : x ∈ dualWeyl ℤ (p + q) (p + q) (LD.blockWt p q w lam2))
    (hx' : intQ _ _ x ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)) :
    (⟨intQ _ _ x, hx'⟩ : VQ p q w lam2) ∈
      (formB p q w lam2).dualSubmodule (DeltaAll (rationalBlockModuleSetting p q w lam2) (DelLR l hl p q w lam2)) := by
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨m, hm, hmy⟩ := (mem_locSpan l hl _ y).1 (deltaAll_le l hl p q w lam2 hy)
  rw [mem_MV] at hmy
  obtain ⟨y', hy', hy'e⟩ := hmy
  obtain ⟨z, hz⟩ := fock_int (p + q) _ hanti x hx y' hy'
  rw [mem_one_iff, zl_mem_iff hl]
  refine ⟨m, hm, z, ?_⟩
  have hc := (hw_norm_pos (LD.blockWt p q w lam2)).ne'
  have e1 : (m : ℚ) * formB p q w lam2 ⟨intQ _ _ x, hx'⟩ y = formB p q w lam2 ⟨intQ _ _ x, hx'⟩ (m • y) := by
    rw [map_zsmul, zsmul_eq_mul]
  rw [e1, formB_apply]
  have e2 : (((m • y : VQ p q w lam2)) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = intQ _ _ y' := by
    rw [hy'e]
  rw [e2]
  change fockQ (intQ (p + q) (p + q) x) (intQ (p + q) (p + q) y') / _ = _
  rw [hz, mul_div_assoc, div_self hc, mul_one]
end Formalism.CohomologicalDescent.LR
