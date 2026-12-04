-- Prove2me | solution 1 for GlobalTheory.PfBCI.nontrivial_locProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:23:00.03625+00:00
-- url     : https://prove2.me/submissions/bf6136ca-1084-479b-b955-af169ca25b91

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCovBySubmodule
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Theorems.hex_bb.hex_fd.Thm_GlobalTheory_PfBCI_nontrivial_of_irr
import Theorems.hex_a3.hex_eb.Thm_GlobalTheory_PfBCI_nontrivial_piTensor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_92.hex_08.Thm_GlobalTheory_SmGL_ProdIrr_exists_indSp_apply_one
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.PfBCI
theorem _root_.solution {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n) (w : HeightOneSpectrum (𝓞 E))
    (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E))) :
    Nontrivial (GlobalTheory.SmGL.IndSp (GlobalTheory.SmGL.stdBlocks N h) (GlobalTheory.SmGL.piTensor fun i => (σ i).ρ)) := by
  have : ∀ i, Nontrivial (σ i).V := fun i => nontrivial_of_irr (σ i).irred
  have : Nontrivial (PiTensorProduct ℂ fun i => (σ i).V) := nontrivial_piTensor
  obtain ⟨u, hu⟩ := exists_ne (0 : PiTensorProduct ℂ fun i => (σ i).V)
  obtain ⟨f, hf, -⟩ := GlobalTheory.SmGL.ProdIrr.exists_indSp_apply_one (GlobalTheory.SmGL.stdBlocks N h)
    (GlobalTheory.SmGL.piTensor fun i => (σ i).ρ) (GlobalTheory.SmGL.isSmooth_piTensor fun i => (σ i).smooth) u
  exact ⟨f, 0, fun h0 => hu (by rw [← hf, h0]; rfl)⟩
end GlobalTheory.PfBCI
