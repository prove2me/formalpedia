-- Prove2me | solution 1 for GlobalTheory.HeightsClauseCompare.van_letE_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:21.950544+00:00
-- url     : https://prove2.me/submissions/0784d5f4-5536-4203-9a50-45c9f167bed9

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_c6.hex_67.Thm_GlobalTheory_HeightsClauseCompare_mem_vanI
import Theorems.hex_68.hex_53.Thm_GlobalTheory_HeightsClauseCompare_van_of_one
import Theorems.hex_fd.hex_de.Thm_GlobalTheory_HeightsClauseCompare_lev_letE
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.HeightsClauseCompare
theorem _root_.solution {ι : Type} [Fintype ι] (nb : Module.Basis ι (LetA O n) ↥(W.N T))
    {i : ZMod n} {ζ : LL} (hζ : QRoot W i ζ) {x : W.DD T} (hx : ∃ k : ℕ, W.Q ^ k • x ∈ W.N T) :
    Van W T i ζ ((letE i : LetA O n) • x) ↔ Van W T i ζ x := by
  obtain ⟨k, hk⟩ := hx
  have hk' : W.Q ^ k • (letE i : LetA O n) • x ∈ W.N T := by
    rw [smul_comm]; exact (W.N T).smul_mem _ hk
  constructor
  · intro H
    refine van_of_one W T nb hζ hk ?_
    have e : W.Q ^ k • x = W.Q ^ k • (letE i : LetA O n) • x + (1 - letE i : LetA O n) • W.Q ^ k • x := by
      rw [smul_comm (W.Q ^ k) (letE i : LetA O n), ← add_smul, add_sub_cancel, one_smul]
    rw [e]
    refine Submodule.add_mem _ (H k hk') (Submodule.smul_mem_smul ?_ hk)
    rw [mem_vanI, map_sub, map_one, lev_letE, sub_self]
    exact dvd_zero _
  · intro H
    refine van_of_one W T nb hζ hk' ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ (H k hk)
end GlobalTheory.HeightsClauseCompare
