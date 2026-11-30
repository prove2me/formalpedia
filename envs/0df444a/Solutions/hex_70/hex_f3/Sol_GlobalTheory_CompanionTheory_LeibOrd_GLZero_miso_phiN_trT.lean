-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.GLZero.miso_phiN_trT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:35:49.673801+00:00
-- url     : https://prove2.me/submissions/5ecbb037-ad14-4e37-9c69-abf27a7871a5

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
import Theorems.hex_06.hex_86.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_twist_trT
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_nonempty_twAct_trT
import Theorems.hex_fc.hex_2f.Thm_GlobalTheory_CompanionTheory_LeibOrd_nonempty_twist_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.GLZero
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} (τ : MRep k (n + 1)) (W : Type) [AddCommGroup W] [Module ℂ W] :
    MIso (phiN ψ (⟨τ.V ⊗[ℂ] W, trT τ.ρ W⟩ : MRep k (n + 1)))
      (⟨(phiN ψ τ).V ⊗[ℂ] W, trT (phiN ψ τ).ρ W⟩ : MRep k n) := by
  obtain ⟨e⟩ := nonempty_twAct_trT (W := W) τ.ρ (MirUin k (n + 1)) (mirChar k ψ n)
    ((levi k (n + 1)).comp (Mir k n).subtype) (levi_stab ψ n) (levi_stab ψ n)
  have h := nonempty_twist_equiv e (dpowM n (-1 / 2))
  rw [twist_trT] at h
  exact h
end GlobalTheory.CompanionTheory.LeibOrd.GLZero
