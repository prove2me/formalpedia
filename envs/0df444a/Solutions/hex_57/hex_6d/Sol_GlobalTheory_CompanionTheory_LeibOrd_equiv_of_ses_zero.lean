-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.equiv_of_ses_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:05:22.198131+00:00
-- url     : https://prove2.me/submissions/938c4d79-a37d-4c55-9bc6-3909b6c46efa

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {G V₀ V₁ V₂ V₃ : Type} [Group G] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  {ρ₀ : Representation ℂ G V₀} {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution (h : Ses ρ₁ ρ₂ ρ₃) [Subsingleton V₃] : Nonempty (ρ₁.Equiv ρ₂) := by
  obtain ⟨f, g, hf, hg, hi, hs, he⟩ := h
  have hsurj : Function.Surjective f := by
    intro y
    have : y ∈ LinearMap.range f := by rw [he]; exact Subsingleton.elim (g y) 0
    exact this
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective f ⟨hi, hsurj⟩) fun x => by
    ext v; exact hf x v⟩
end GlobalTheory.CompanionTheory.LeibOrd
