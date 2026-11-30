-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocO.exists_polyBall_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:46.756854+00:00
-- url     : https://prove2.me/submissions/378fcdfa-fd10-47b2-b884-02c991ec994d

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
import Theorems.hex_a5.hex_7f.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_mem_polyBall
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_CompanionTheory_MirFourier_isOpen_polyBall
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_CompanionTheory_MirFourier_polyBall_mono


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
theorem _root_.solution (n : ℕ) {K : Set (Fin n → k)} (hK : IsCompact K) :
    ∃ s : kˣ, ∀ a ∈ K, Multiplicative.ofAdd a ∈ polyBall (k := k) n s := by
  have hcov : K ⊆ ⋃ s : kˣ, {a | Multiplicative.ofAdd a ∈ polyBall (k := k) n s} := fun a _ => by
    obtain ⟨s, hs⟩ := exists_mem_polyBall (k := k) (Multiplicative.ofAdd a)
    exact Set.mem_iUnion.2 ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hK.elim_directed_cover _
    (fun s => (isOpen_polyBall n s).preimage continuous_ofAdd) hcov (by
      intro s₁ s₂
      rcases le_total (ValuativeRel.valuation k (s₁ : k)) (ValuativeRel.valuation k (s₂ : k)) with h | h
      · exact ⟨s₂, fun a ha => polyBall_mono n h ha, fun a ha => ha⟩
      · exact ⟨s₁, fun a ha => ha, fun a ha => polyBall_mono n h ha⟩)
  exact ⟨s, hs⟩
end GlobalTheory.CompanionTheory.BZPhiPG.LocO
