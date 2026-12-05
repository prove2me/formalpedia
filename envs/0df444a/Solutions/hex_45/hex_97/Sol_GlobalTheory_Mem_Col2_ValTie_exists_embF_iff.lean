-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ValTie.exists_embF_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:13.901423+00:00
-- url     : https://prove2.me/submissions/7b7e916e-37d8-406c-976f-09db5a34ac2b

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Theorems.hex_26.hex_c4.Thm_Formalism_L2_Col_evFr_injective
import Theorems.hex_91.hex_b7.Thm_GlobalTheory_Mem_Col2_Law_embF_mem
import Theorems.hex_47.hex_67.Thm_GlobalTheory_Mem_Col2_Law_evV_rho
import Theorems.hex_32.hex_36.Thm_GlobalTheory_Mem_Col2_ValTie_exists_VV_of_mem_RatPol
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_Mem_Col2_ValTie_map_mem_RatPol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ValTie
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
open Formalism.L2.Col Formalism.L2.DIV
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
theorem solution (h : (S.fam emb lam).Ok) (φ : S.Cl → GlobalTheory.Mem.Col2.Fr emb σ n → ℂ) :
    (∃ x, S.embF emb σ lam h x = φ) ↔ φ ∈ S.Fi emb σ lam ∧ ∀ c, ∃ P ∈ RatPol σ lam, φ c = fnOf _ (shiftOf lam) 1 P := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Law.embF_mem S emb σ lam h x, fun c => ⟨_, map_mem_RatPol σ lam (x.1 c).2, rfl⟩⟩
  · rintro ⟨hφ, hv⟩
    have hv' : ∀ c, ∃ v : VV K lam, φ c = evV emb 1 lam σ v := fun c => by
      obtain ⟨P, hP, e⟩ := hv c
      obtain ⟨F, hF, rfl⟩ := exists_VV_of_mem_RatPol σ lam hP
      exact ⟨⟨F, hF⟩, e⟩
    choose v hv using hv'
    refine ⟨⟨v, fun c g => ?_⟩, funext fun c => (hv c).symm⟩
    have e : evV emb 1 lam σ (S.rho emb lam c.1 g.1 (v c)) = evV emb 1 lam σ (v c) := by
      rw [Law.evV_rho, ← hv c]
      exact (hφ c).2 g
    exact Subtype.ext (evFr_injective _ _ σ (stdFrC _) e)
