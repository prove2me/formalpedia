-- Prove2me | solution 1 for GlobalTheory.NL.PhiSpanKer.mem_sum_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:54:32.72528+00:00
-- url     : https://prove2.me/submissions/39809460-06bc-4be4-aa9d-586de2183f22

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecompositionStatement
import Definitions.hex_96.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFrobeniusFlatCrystallineStatement
import Definitions.hex_e4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelMemFrobeniusSpanAfterQPow
import Theorems.hex_5c.hex_62.Thm_P2M_GlobalTheory_NL_PhiSpanKer__D_smulA__9d6e79f18665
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PhiSpanKer
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {m : ℕ} (u : Fin m → LetA O n)
theorem solution (T : LocLat G Qp LL O) (S : Submodule (LetA O n) (W.DD T))
    (hdec : ∀ a : LetA O n, ∃ c : Fin m → LetA O n, a = ∑ j, u j * W.φA (c j))
    {w : W.DD T} (hw : w ∈ φspan W T S) :
    ∃ z : Fin m → W.DD T, (∀ j, z j ∈ S) ∧ w = ∑ j, u j • W.φD T (z j) := by
  have hadd : ∀ w w' : W.DD T,
      (∃ z : Fin m → W.DD T, (∀ j, z j ∈ S) ∧ w = ∑ j, u j • W.φD T (z j)) →
      (∃ z : Fin m → W.DD T, (∀ j, z j ∈ S) ∧ w' = ∑ j, u j • W.φD T (z j)) →
      ∃ z : Fin m → W.DD T, (∀ j, z j ∈ S) ∧ w + w' = ∑ j, u j • W.φD T (z j) := by
    rintro w w' ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    refine ⟨z + z', fun j => S.add_mem (hz j) (hz' j), ?_⟩
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  have key : ∀ w ∈ φspan W T S, ∀ a : LetA O n,
      ∃ z : Fin m → W.DD T, (∀ j, z j ∈ S) ∧ a • w = ∑ j, u j • W.φD T (z j) := by
    intro w hw
    unfold φspan at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      intro a
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hdec a
      refine ⟨fun j => c j • y, fun j => S.smul_mem _ hy, ?_⟩
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [φD_smulA', mul_smul]
    | zero => intro a; exact ⟨0, fun j => S.zero_mem, by simp⟩
    | add x y _ _ hx hy => intro a; rw [smul_add]; exact hadd _ _ (hx a) (hy a)
    | smul b x _ hx => intro a; rw [smul_smul]; exact hx (a * b)
  simpa using key w hw 1
