-- Prove2me | solution 1 for GlobalTheory.LevelHecke.PairToLevel.unit_fun
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:35:32.369738+00:00
-- url     : https://prove2.me/submissions/4a40244f-6278-42bb-ac65-07938dd24e0a

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
import Theorems.hex_85.hex_37.Thm_GlobalTheory_LevelHecke_PairToLevel_span_fun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
theorem solution {A R M n : Type} [CommRing A] [CommRing R] [Algebra R A] [AddCommGroup M] [Module R M] [Fintype n]
    (Λ : Submodule R (n → A)) (f : Λ →ₗ[R] M) (B1 B2 : Matrix n n A) (w w' : n → A) (s : R) (e : w = s • w')
    (h : ∃ h1 h2, f ⟨B1 *ᵥ w', h1⟩ = f ⟨B2 *ᵥ w', h2⟩) :
    ∃ h1 h2, f ⟨B1 *ᵥ w, h1⟩ = f ⟨B2 *ᵥ w, h2⟩ := by
  exact span_fun Λ f B1 B2 {w'} (by rintro _ rfl; exact h) w (e ▸ Submodule.smul_mem _ s (Submodule.subset_span rfl))
