-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:01:09.014218+00:00
-- url     : https://prove2.me/submissions/d8b6684a-0239-452f-b20c-715fedfb747b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_ZM_FormsFamily_forms_finite
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_ker
import Theorems.hex_11.hex_48.Thm_GlobalTheory_ZM_FormsFamily_finrank_range_ev_add_dimDeg
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_baseChange_ker_of_comp_comp_eq
import Theorems.hex_89.hex_b1.Thm_GlobalTheory_exists_comp_comp_eq_of_isLocallyConstant_finrank_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution [IsReduced R] [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R) (ρ : ℚ)
    (h : ∀ (K : Type) [Field K] (x : R →+* K), (dimDeg (vanIdeal d fun h i => x (p h i)) d : ℚ) = ρ)
    (B : Type) [CommRing B] (x : R →+* B) :
    (vanIdeal d p).map (map x) = vanIdeal d fun h i => x (p h i) := by
  haveI := forms_finite (R := R) (σ := σ) d
  letI := x.toAlgebra
  obtain ⟨s, hs⟩ := exists_comp_comp_eq_of_isLocallyConstant_finrank_range (ev d p)
    (IsLocallyConstant.of_constant _ fun q q' => by
      have h1 := finrank_range_ev_add_dimDeg q.asIdeal.ResidueField d p
      have h2 := finrank_range_ev_add_dimDeg q'.asIdeal.ResidueField d p
      have h3 := Nat.cast_injective (R := ℚ) ((h _ (algebraMap R q.asIdeal.ResidueField)).trans
        (h _ (algebraMap R q'.asIdeal.ResidueField)).symm)
      omega)
  exact map_vanIdeal_of_ker B d p (baseChange_ker_of_comp_comp_eq _ s hs B)
end GlobalTheory.ZM.FormsFamily
