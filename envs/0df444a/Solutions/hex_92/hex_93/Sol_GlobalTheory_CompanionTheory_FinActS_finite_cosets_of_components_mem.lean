-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinActS.finite_cosets_of_components_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:24:47.346377+00:00
-- url     : https://prove2.me/submissions/a6bac7d1-e4e5-42f3-bfe5-31d143c9c769

import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_5f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotient
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActS
namespace GlobalTheory.CompanionTheory.FinActS
theorem _root_.solution
    {ι Γ : Type} [Group Γ] {Hl : ι → Type} [∀ i, Group (Hl i)] (p : ∀ i, Γ →* Hl i)
    (V : ∀ i, Subgroup (Hl i)) (Q : ∀ i, Set (Hl i))
    (hQ : ∀ i, ∀ x ∈ Q i, ∀ u ∈ V i, x * u ∈ Q i)
    (hQf : ∀ i, {q : Hl i ⧸ V i | q.out ∈ Q i}.Finite)
    (hQV : ∀ᶠ i in cofinite, Q i ⊆ V i) :
    {q : Γ ⧸ (⨅ i, (V i).comap (p i)) | ∀ i, p i q.out ∈ Q i}.Finite := by
  have hT : {i | ¬ Q i ⊆ V i}.Finite := Filter.eventually_cofinite.mp hQV
  haveI : Finite {i | ¬ Q i ⊆ V i} := hT.to_subtype
  let f : Γ ⧸ (⨅ i, (V i).comap (p i)) → ∀ i : {i | ¬ Q i ⊆ V i}, Hl i.1 ⧸ V i.1 :=
    fun q i => ((p i.1 q.out : Hl i.1) : Hl i.1 ⧸ V i.1)
  have hfin : (Set.univ.pi fun i : {i | ¬ Q i ⊆ V i} =>
      {c : Hl i.1 ⧸ V i.1 | c.out ∈ Q i.1}).Finite :=
    Set.Finite.pi fun i => hQf i.1
  refine Set.Finite.of_injOn (f := f) ?_ ?_ hfin
  · intro q hq i _
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (V i.1) (p i.1 q.out)
    show (((p i.1 q.out : Hl i.1) : Hl i.1 ⧸ V i.1)).out ∈ Q i.1
    rw [hh]
    exact hQ i.1 _ (hq i.1) _ h.2
  · intro q hq q' hq' hfq
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.mpr ?_
    refine Subgroup.mem_iInf.mpr fun i => ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    by_cases hi : Q i ⊆ V i
    · exact (V i).mul_mem ((V i).inv_mem (hi (hq i))) (hi (hq' i))
    · exact QuotientGroup.eq.mp (congrFun hfq ⟨i, hi⟩)
end GlobalTheory.CompanionTheory.FinActS
