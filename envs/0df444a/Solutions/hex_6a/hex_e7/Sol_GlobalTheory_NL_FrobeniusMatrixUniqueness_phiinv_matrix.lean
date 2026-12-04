-- Prove2me | solution 1 for GlobalTheory.NL.FrobeniusMatrixUniqueness.phiinv_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:05:20.646051+00:00
-- url     : https://prove2.me/submissions/2f700c0d-3dc6-4d40-a488-b6c5dd47b537

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
import Theorems.hex_e3.hex_1e.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_exists_pow_uniform
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_coords
import Theorems.hex_d0.hex_eb.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
import Theorems.hex_eb.hex_32.Thm_P2M_GlobalTheory_NL_InvX__D_smulA_0bc98b081434
import Theorems.hex_95.hex_cc.Thm_P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
open Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.FrobeniusMatrixUniqueness
theorem _root_.solution {r : ℕ} {S : Submodule (LetA O n) (W.DD T)} (bS : Module.Basis (Fin r) (LetA O n) ↥S)
    (h : ∀ y ∈ S, ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T S) :
    ∃ (e : ℕ) (P : Matrix (Fin r) (Fin r) (LetA O n)),
      ∀ k, ∑ i, P i k • W.φD T (bS i) = W.Q ^ e • (bS k : W.DD T) := by
  have hspan : φspan W T S ≤ Submodule.span (LetA O n) (Set.range fun i => W.φD T (bS i)) := by
    rw [φspan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := coords bS hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [φD_smulA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨e, he⟩ := exists_pow_uniform W.Q (fun k => (bS k : W.DD T))
    (S := Submodule.span (LetA O n) (Set.range fun i => W.φD T (bS i)))
    (fun k => let ⟨e, he⟩ := h _ (bS k).2; ⟨e, hspan he⟩)
  choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun (LetA O n)).1 (he k)
  exact ⟨e, Matrix.of fun i k => c k i, hc⟩
end GlobalTheory.NL.FrobeniusMatrixUniqueness
