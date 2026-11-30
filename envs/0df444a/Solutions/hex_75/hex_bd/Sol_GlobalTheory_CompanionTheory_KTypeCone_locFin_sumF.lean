-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.locFin_sumF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:33:56.132164+00:00
-- url     : https://prove2.me/submissions/fd88fa8d-1519-4a8d-8996-f31781af8d51

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_KTypeCone_kF_sumF
import Theorems.hex_a2.hex_34.Thm_GlobalTheory_CompanionTheory_KTypeCone_exists_prod_sub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    (hE : ∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ w ∈ S, kF E1 E2 a b w ∈ S)
    (hF : ∀ x : W, ∃ S : Submodule ℂ W, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ w ∈ S, kF F1 F2 a b w ∈ S) (y : 𝐘) :
    ∃ S : Submodule ℂ 𝐘, FiniteDimensional ℂ S ∧ y ∈ S ∧
      ∀ a b, ∀ w ∈ S, kF (sumF E1 F1) (sumF E2 F2) a b w ∈ S := by
  obtain ⟨S1, h1, m1, s1⟩ := hE y.ofLp.1
  obtain ⟨S2, h2, m2, s2⟩ := hF y.ofLp.2
  haveI := h1
  haveI := h2
  obtain ⟨S, hS, hm⟩ := exists_prod_sub S1 S2
  refine ⟨S, hS, (hm y).2 ⟨m1, m2⟩, fun a b w hw => ?_⟩
  have hw' := (hm w).1 hw
  rw [hm, kF_sumF]
  exact ⟨s1 a b _ hw'.1, s2 a b _ hw'.2⟩
end GlobalTheory.CompanionTheory.KTypeCone
