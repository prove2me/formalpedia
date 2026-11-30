-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.exists_dimDeg_vanIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:02:07.332126+00:00
-- url     : https://prove2.me/submissions/094634fe-c306-469a-aede-6462c097e19a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_11.hex_48.Thm_GlobalTheory_ZM_FormsFamily_finrank_range_ev_add_dimDeg
import Theorems.hex_19.hex_92.Thm_GlobalTheory_ZM_FormsFamily_exists_finrank_le
import Theorems.hex_80.hex_a8.Thm_GlobalTheory_finrank_baseChange_coker_add_finrank_range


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
theorem _root_.solution [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R)
    (K : Type) [Field K] (x : R →+* K) :
    ∃ f : R, x f ≠ 0 ∧ ∀ (L : Type) [Field L] (y : R →+* L), y f ≠ 0 →
      dimDeg (vanIdeal d fun h i => y (p h i)) d ≤ dimDeg (vanIdeal d fun h i => x (p h i)) d := by
  letI := Fintype.ofFinite Hh
  letI := x.toAlgebra
  obtain ⟨f, hf, h⟩ := exists_finrank_le (R := R) ((Hh → R) ⧸ LinearMap.range (ev d p)) K
  refine ⟨f, hf, fun L _ y hy => ?_⟩
  letI := y.toAlgebra
  have h1 := h L hy
  have h2 := finrank_range_ev_add_dimDeg K d p
  have h3 := finrank_range_ev_add_dimDeg L d p
  have h4 := finrank_baseChange_coker_add_finrank_range K (ev d p)
  have h5 := finrank_baseChange_coker_add_finrank_range L (ev d p)
  rw [Module.finrank_eq_nat_card_basis ((Pi.basisFun R Hh).baseChange K)] at h4
  rw [Module.finrank_eq_nat_card_basis ((Pi.basisFun R Hh).baseChange L)] at h5
  change _ + dimDeg (vanIdeal d fun h i => x (p h i)) d = _ at h2
  change _ + dimDeg (vanIdeal d fun h i => y (p h i)) d = _ at h3
  omega
end GlobalTheory.ZM.FormsFamily
