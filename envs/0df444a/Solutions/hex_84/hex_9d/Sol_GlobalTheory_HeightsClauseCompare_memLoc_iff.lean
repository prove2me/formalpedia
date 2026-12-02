-- Prove2me | solution 1 for GlobalTheory.HeightsClauseCompare.memLoc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:14:34.844515+00:00
-- url     : https://prove2.me/submissions/eefd0344-9254-4a60-9dc9-15b78adc96ec

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_HeightsClauseCompare_simple_zero
import Theorems.hex_c6.hex_67.Thm_GlobalTheory_HeightsClauseCompare_mem_vanI
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_HeightsClauseCompare_mem_smul_iff
import Theorems.hex_68.hex_53.Thm_GlobalTheory_HeightsClauseCompare_van_of_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
    {i : ZMod n} {ζ : LL} (hζ : QRoot W i ζ) {y : W.DD T} (hy : MemInv W T i y) :
    MemLoc W T i ζ y ↔ Van W T i ζ y := by
  obtain ⟨w, hw, hQ⟩ := simple_zero W i ζ hζ
  constructor
  · rintro ⟨k, hk, z, hz⟩
    have hk' := ((mem_Nl_iff W T i _).1 hk).1
    refine van_of_one W T nb hζ hk' ((mem_smul_iff W T nb _ _ hk').2 fun j => ?_)
    have hle : W.Nl T i ≤ W.N T := fun x hx => ((mem_Nl_iff W T i _).1 hx).1
    let f : ↥(W.Nl T i) →ₗ[LetA O n] LocRing W i ζ :=
      (Algebra.linearMap (LetA O n) (LocRing W i ζ)).comp
        ((nb.coord j).comp (Submodule.inclusion hle))
    have h1 := congrArg (f.liftBaseChange (LocRing W i ζ)) hz
    rw [map_smul, LinearMap.liftBaseChange_tmul, one_smul, smul_eq_mul] at h1
    rw [mem_vanI]
    have h2 : W.lev i ζ (nb.repr ⟨_, hk'⟩ j) = W.lev i ζ (W.Q ^ k) *
      (show PowerSeries LL from f.liftBaseChange (LocRing W i ζ) z) := h1
    rw [h2, map_pow, hQ, mul_pow, mul_assoc]
    exact dvd_mul_right _ _
  · intro H
    obtain ⟨k, hk⟩ := hy
    obtain ⟨hk', he⟩ := (mem_Nl_iff W T i _).1 hk
    refine ⟨k, hk, ?_⟩
    have key : ∀ m ∈ vanI W i ζ k • W.N T, ∃ (hm : (letE i : LetA O n) • m ∈ W.Nl T i)
        (z : Nloc W T i ζ), (1 : LocRing W i ζ) ⊗ₜ[LetA O n] (⟨_, hm⟩ : ↥(W.Nl T i)) =
          (algebraMap (LetA O n) (LocRing W i ζ) (W.Q ^ k)) • z := by
      intro m hm
      refine Submodule.smul_induction_on hm (fun a ha z hz => ?_) ?_
      · refine ⟨letE_smul_mem W T i ((W.N T).smul_mem a hz), ?_⟩
        have hd : W.lev i ζ (W.Q ^ k) ∣ W.lev i ζ a := by
          rw [map_pow, hQ, mul_pow, (hw.pow k).mul_right_dvd]
          exact (mem_vanI W).1 ha
        obtain ⟨c, hc⟩ := hd
        refine ⟨(show LocRing W i ζ from c) ⊗ₜ[LetA O n]
          (⟨_, letE_smul_mem W T i hz⟩ : ↥(W.Nl T i)), ?_⟩
        have e : (⟨_, letE_smul_mem W T i ((W.N T).smul_mem a hz)⟩ : ↥(W.Nl T i)) =
            a • (⟨_, letE_smul_mem W T i hz⟩ : ↥(W.Nl T i)) := Subtype.ext (smul_comm _ _ _)
        rw [e, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          Algebra.smul_def, mul_one]
        congr 1
      · rintro a b ⟨ha, za, ha'⟩ ⟨hb, zb, hb'⟩
        refine ⟨by rw [smul_add]; exact Submodule.add_mem _ ha hb, za + zb, ?_⟩
        rw [smul_add _ za zb, ← ha', ← hb', ← TensorProduct.tmul_add]
        congr 1
        exact Subtype.ext (smul_add _ _ _)
    obtain ⟨hm, z, hz⟩ := key _ (H k hk')
    refine ⟨z, ?_⟩
    rw [← hz]
    congr 1
    exact Subtype.ext he.symm
end GlobalTheory.HeightsClauseCompare
