-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.perpD_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:58.020859+00:00
-- url     : https://prove2.me/submissions/edb75b42-6ad0-425a-aee5-8207b41e8483

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_88.hex_8a.Thm_GlobalTheory_CompanionTheory_NonEll_mem_perpD_iff
import Theorems.hex_8c.hex_1d.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_left
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_right
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_CompanionTheory_NonEll_eq_zero_of_right
import Theorems.hex_c4.hex_96.Thm_GlobalTheory_CompanionTheory_NonEll_eigSum_orth
import Theorems.hex_9b.hex_33.Thm_GlobalTheory_CompanionTheory_NonEll_eigSum_sup
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NonEll
theorem _root_.solution (D : GL (Fin n) ℂ) (hs : (nrmC D).val.charpoly.Separable) {P Q R P' : ℂ → Prop}
    (hPQ : ∀ μ ν, P μ → Q ν → conj μ * ν ≠ 1) (hQR : ∀ μ, Q μ ∨ R μ) (hPP : ∀ μ, P μ ∨ P' μ)
    (hPR : ∀ μ ν, P' μ → R ν → conj μ * ν ≠ 1) :
    perpD (starRingEnd ℂ) D (eigSum D P) = eigSum D Q := by
  apply le_antisymm
  · intro y hy
    rw [mem_perpD_iff] at hy
    have hy' : y ∈ eigSum D Q ⊔ eigSum D R := by rw [eigSum_sup D hs hQR]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
    have hb0 : b = 0 := by
      refine eq_zero_of_right D b fun x => ?_
      have hx : x ∈ eigSum D P ⊔ eigSum D P' := by rw [eigSum_sup D hs hPP]; trivial
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
      have h1 : formB D p b = 0 := by
        have := hy p hp
        rwa [formB_add_right, eigSum_orth D hPQ hp ha, zero_add] at this
      rw [formB_add_left, h1, eigSum_orth D hPR hq hb, add_zero]
    rw [hb0, add_zero]
    exact ha
  · intro y hy
    rw [mem_perpD_iff]
    exact fun x hx => eigSum_orth D hPQ hx hy
end GlobalTheory.CompanionTheory.NonEll
