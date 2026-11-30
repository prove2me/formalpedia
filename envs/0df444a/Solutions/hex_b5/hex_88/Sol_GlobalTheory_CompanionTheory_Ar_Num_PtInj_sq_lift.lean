-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.sq_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:52.243131+00:00
-- url     : https://prove2.me/submissions/7c1c7c3e-063b-4e75-9d50-a0a8b92efb87

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (ψ : Y → X) (h0 : ψ 0 = 0)
    (M : Submodule R (X → C)) {f : Y → C}
    (hf : f ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C ψ)))) :
    ∃ g ∈ sqIdeal (augIdeal M), LinearMap.funLeft R C ψ g = f := by
  have hlift : ∀ f ∈ augIdeal (M.map (LinearMap.funLeft R C ψ)),
      ∃ g ∈ augIdeal M, LinearMap.funLeft R C ψ g = f := by
    rintro f ⟨⟨g, hg, rfl⟩, hf0⟩
    refine ⟨g, ⟨hg, ?_⟩, rfl⟩
    have : g (ψ 0) = 0 := hf0
    rw [h0] at this
    exact this
  induction hf using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨f, hf, f', hf', rfl⟩ := hh
    obtain ⟨g, hg, rfl⟩ := hlift f hf
    obtain ⟨g', hg', rfl⟩ := hlift f' hf'
    exact ⟨g * g', Submodule.subset_span ⟨g, hg, g', hg', rfl⟩, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨g', hg', rfl⟩ := hb
    exact ⟨g + g', Submodule.add_mem _ hg hg', map_add _ _ _⟩
  | smul r a _ ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    exact ⟨r • g, Submodule.smul_mem _ r hg, map_smul _ _ _⟩
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
