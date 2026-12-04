-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.kAt_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:03:05.276482+00:00
-- url     : https://prove2.me/submissions/9b29cd95-8a18-4034-b771-8f865985b5e8

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_ee.hex_d4.Thm_Formalism_IndefR_Fock_IoExist_kAt_self
import Theorems.hex_8a.hex_95.Thm_Formalism_IndefR_Fock_IoExist_kAt_ne
import Theorems.hex_60.hex_6a.Thm_Formalism_IndefR_Fock_IoExist_jm_eq_sgnDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m : ℕ}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau) (ε : Fin m → Bool) (hε : ∀ i, ε i = decide ((i : ℕ) < p τ))
    (k : Matrix (Fin m) (Fin m) ℂ) (hk : k ∈ Formalism.REAL.Kset ε) (τ' : D.what₂.Tau) :
    kAt τ k τ' * sgnDiag p τ' = sgnDiag p τ' * kAt τ k τ' ∧ kAt τ k τ' ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  by_cases e : τ' = τ
  · subst e
    rw [kAt_self, ← jm_eq_sgnDiag p τ' ε hε]
    exact ⟨hk.2, hk.1⟩
  · rw [kAt_ne k e]
    exact ⟨by rw [Matrix.one_mul, Matrix.mul_one], one_mem _⟩
end Formalism.IndefR.Fock.IoExist
