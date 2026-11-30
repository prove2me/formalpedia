-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocO.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:14.450566+00:00
-- url     : https://prove2.me/submissions/4bf29109-fb8c-4b07-b7dc-0b79fc9216b2

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
import Theorems.hex_09.hex_cc.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_vEl_mem
import Theorems.hex_5e.hex_1c.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_avgVanish_translate
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_avgVanish_at
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mirUin_normal
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_89.Thm_GlobalTheory_T_mirabolic_double_coset_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.MirFourier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocO
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (f : XS τ σ) (h0 : eO ψ f = 0)
    (p : Mir k ((i + 1) + t + 1)) (hp : p ∉ Cl k i t),
  AvgVanish (HPG k (i + 1) (t + 1)) (sigX τ σ) (MirUin k ((i + 1) + t + 1)) (mirChar k ψ ((i + 1) + t)) f p := by
  intro k _ _ _ _ i t ψ hψ τ σ hτ _ f h0 p hp
  obtain ⟨h, hh, d, m, rfl⟩ := (GlobalTheory.T.mirabolic_double_coset_decomposition k i t).2 p hp
  rw [mul_assoc _ (wEl k i t)]
  have hq : qO τ σ ψ (intO f (wEl k i t * sEmb k ((i + 1) + t) m)) = 0 := by
    have hc : i + (t + 1) = (i + 1) + t := by omega
    have h1 := congrFun h0 ((castM k hc).symm m)
    have h2 : ((dpowM (i + (t + 1)) (-1 / 2) ((castM k hc).symm m) : ℂˣ) : ℂ) •
        qO τ σ ψ (intO f (wEl k i t * sEmb k _ (castM k hc ((castM k hc).symm m)))) = 0 := h1
    rw [MulEquiv.apply_symm_apply] at h2
    exact (smul_eq_zero.1 h2).resolve_left (Units.ne_zero _)
  refine avgVanish_translate _ _ _ _ f _ h _ hh ?_ (avgVanish_at ψ hψ τ σ hτ f m _ rfl hq)
  exact (Grp.mirUin_normal (k := k) ((i + 1) + t + 1)).conj_mem' _ (vEl_mem i t _) _
end GlobalTheory.CompanionTheory.BZPhiPG.LocO
