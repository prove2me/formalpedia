-- Prove2me | solution 1 for GlobalTheory.Published.BesselUniquenessReal.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:16.086896+00:00
-- url     : https://prove2.me/submissions/e0b2f101-ce6a-48b3-b9e7-a8233374f045

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a4.hex_62.Thm_GlobalTheory_SmVec_isIrredOn_trRep
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_SmVec_isURepOn_trRep
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_SmVec_sm_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants GlobalTheory.SmVec Matrix
open GlobalTheory GlobalTheory.Published
open GlobalTheory.RealBessel
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Mult
namespace GlobalTheory.Published
namespace BesselUniquenessReal
theorem _root_.solution (hB : BesselUniquenessReal) {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
    (M : DSModel V S) (τ : D.what₂.Tau) {m r : ℕ} {J₀ : Matrix (Fin m) (Fin m) ℂ} {F : Matrix (Fin V.rank) (Fin m) ℂ}
    {e : Matrix (Fin V.rank) (Fin r) ℂ} {z : Fin V.rank → ℂ} (hf : IsFrame (gramAt D V τ) J₀ F e z)
    {χ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ} (hχ : IsGeneric (gramAt D V τ) e z χ)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {π₀ : Matrix (Fin m) (Fin m) ℂ → Module.End ℂ W} (hπ : IsContIrred (UH J₀) π₀) :
    Module.rank ℂ (besselForms (gramAt D V τ) J₀ F e χ (M.rep τ) π₀ (M.sm τ)) ≤ 1 := by
  obtain ⟨hc, -, hU, hI, -⟩ := M.ds τ
  rw [sm_eq M τ]
  exact hB _ _ _ _ _ _ _ _ hf χ hχ _ _ (isURepOn_trRep (M.fr_unit τ) (M.fr_gram τ) hU)
    (isIrredOn_trRep (M.fr_unit τ) (M.fr_gram τ) hI) W π₀ hπ
end BesselUniquenessReal
end GlobalTheory.Published
