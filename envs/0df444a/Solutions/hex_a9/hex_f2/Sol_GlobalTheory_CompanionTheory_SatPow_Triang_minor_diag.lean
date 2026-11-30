-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.Triang.minor_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:58.390466+00:00
-- url     : https://prove2.me/submissions/dc651ce4-0f10-4427-bc20-cda5cefdd637

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
import Theorems.hex_3f.hex_dc.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_v_sign_smul
import Theorems.hex_61.hex_fd.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_perm_sum_eq
import Theorems.hex_42.hex_7d.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_term_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SatPow.Triang
theorem _root_.solution {M : Matrix (Fin n) (Fin n) L} (hM : IwEnt M) (hd : ∀ i, Valued.v (M i i) = 1)
    {f : ι → Fin n} (hf : Function.Injective f) : Valued.v (M.submatrix f f).det = 1 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
  have h1 : Valued.v (Equiv.Perm.sign (1 : Equiv.Perm ι) • ∏ x, (M.submatrix f f) ((1 : Equiv.Perm ι) x) x) = 1 := by
    rw [v_sign_smul, map_prod]
    exact Finset.prod_eq_one fun x _ => hd _
  have h2 : Valued.v (∑ s ∈ Finset.univ.erase (1 : Equiv.Perm ι),
      Equiv.Perm.sign s • ∏ x, (M.submatrix f f) (s x) x) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun s hs => ?_
    have hs1 : s ≠ 1 := Finset.ne_of_mem_erase hs
    by_cases hex : ∃ x, f x < f (s x)
    · obtain ⟨x, hx⟩ := hex
      exact term_lt hM f f s hx
    · exfalso
      push_neg at hex
      apply hs1
      ext x
      have := perm_sum_eq s (fun x => ((f x).val : ℤ)) (fun x => by exact_mod_cast hex x) x
      have e : f (s x) = f x := Fin.ext (by exact_mod_cast this)
      rw [hf e]; rfl
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]
end GlobalTheory.CompanionTheory.SatPow.Triang
