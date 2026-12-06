-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.fd_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:16.749634+00:00
-- url     : https://prove2.me/submissions/89361959-a267-4fea-84b7-fe872599de38

import Definitions.hex_61.hex_c0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EisensteinNormSumRationalInvariant
import Definitions.hex_4f.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsFirstChernFamily
import Definitions.hex_54.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_AddFDOfCover
import Definitions.hex_35.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_InclRSmul
import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
open scoped Pointwise
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableAdd X] [MeasurableAdd Y] {Γ : AddSubgroup X} {Δ : AddSubgroup Y} [Countable Γ] [Countable Δ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant] [ν.IsAddRightInvariant] {s : Set X} {t : Set Y}
    (hs : IsAddFundamentalDomain Γ s μ) (ht : IsAddFundamentalDomain Δ t ν) :
    IsAddFundamentalDomain (Γ.prod Δ) (s ×ˢ t) (μ.prod ν) := by
  have key : ∀ (g : Γ.prod Δ) (p : X × Y), p ∈ g +ᵥ (s ×ˢ t) ↔ (-(g : X × Y).1 + p.1 ∈ s ∧ -(g : X × Y).2 + p.2 ∈ t) :=
    fun g p => by rw [Set.mem_vadd_set_iff_neg_vadd_mem]; rfl
  refine ⟨hs.nullMeasurableSet.prod ht.nullMeasurableSet, ?_, ?_⟩
  · have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hs.ae_covers
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae ht.ae_covers
    filter_upwards [h1, h2] with p hp1 hp2
    obtain ⟨a, ha⟩ := hp1
    obtain ⟨b, hb⟩ := hp2
    exact ⟨⟨((a : X), (b : Y)), AddSubgroup.mem_prod.2 ⟨a.2, b.2⟩⟩, ha, hb⟩
  · intro g g' hne
    have m1 : ∀ g : Γ.prod Δ, (g : X × Y).1 ∈ Γ := fun g => (AddSubgroup.mem_prod.1 g.2).1
    have m2 : ∀ g : Γ.prod Δ, (g : X × Y).2 ∈ Δ := fun g => (AddSubgroup.mem_prod.1 g.2).2
    by_cases h1 : (g : X × Y).1 = (g' : X × Y).1
    · have h2 : (g : X × Y).2 ≠ (g' : X × Y).2 := fun h2 => hne (Subtype.ext (Prod.ext h1 h2))
      have hd : AEDisjoint ν ((⟨_, m2 g⟩ : Δ) +ᵥ t) ((⟨_, m2 g'⟩ : Δ) +ᵥ t) :=
        ht.aedisjoint fun h => h2 (congrArg Subtype.val h)
      refine measure_mono_null (t := Set.univ ×ˢ (((⟨_, m2 g⟩ : Δ) +ᵥ t) ∩ ((⟨_, m2 g'⟩ : Δ) +ᵥ t))) ?_ ?_
      · rintro p ⟨hp, hp'⟩
        rw [key] at hp hp'
        exact ⟨trivial, Set.mem_vadd_set_iff_neg_vadd_mem.2 hp.2, Set.mem_vadd_set_iff_neg_vadd_mem.2 hp'.2⟩
      · rw [Measure.prod_prod, show ν _ = 0 from hd, mul_zero]
    · have hd : AEDisjoint μ ((⟨_, m1 g⟩ : Γ) +ᵥ s) ((⟨_, m1 g'⟩ : Γ) +ᵥ s) :=
        hs.aedisjoint fun h => h1 (congrArg Subtype.val h)
      refine measure_mono_null (t := (((⟨_, m1 g⟩ : Γ) +ᵥ s) ∩ ((⟨_, m1 g'⟩ : Γ) +ᵥ s)) ×ˢ Set.univ) ?_ ?_
      · rintro p ⟨hp, hp'⟩
        rw [key] at hp hp'
        exact ⟨⟨Set.mem_vadd_set_iff_neg_vadd_mem.2 hp.1, Set.mem_vadd_set_iff_neg_vadd_mem.2 hp'.1⟩, trivial⟩
      · rw [Measure.prod_prod, show μ _ = 0 from hd, zero_mul]
end PositivityTheory.SiegelWeilFormula.Act.C5
