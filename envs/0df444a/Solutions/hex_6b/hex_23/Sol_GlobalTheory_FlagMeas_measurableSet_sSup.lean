-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurableSet_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:02:51.432116+00:00
-- url     : https://prove2.me/submissions/3af5cc55-f8e5-418b-b985-9a39f68c5db5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_df.hex_40.Thm_GlobalTheory_FlagMeas_countable_fg
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
namespace GlobalTheory.FlagMeas
private theorem countable_E' (I : AutInst) : Countable I.E :=
  (Module.finBasis ℚ I.E).equivFun.toEquiv.injective.countable
end GlobalTheory.FlagMeas
end
end

set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (p : I.GA → Submodule (𝓞 I.E) (Fin I.n → I.E) → Prop)
    (hfg : ∀ x N, p x N → N.FG) (hp : ∀ N, N.FG → MeasurableSet {x | p x N})
    (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) : MeasurableSet {x | S = sSup {N | p x N}} := by
  have := countable_E' I
  have : Countable ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG} := (countable_fg I).to_subtype
  have hmem : ∀ y : Fin I.n → I.E, Measurable fun x : I.GA => y ∈ sSup {N | p x N} := by
    intro y
    have e : (fun x : I.GA => y ∈ sSup {N | p x N}) = fun x =>
        ∃ s : Finset ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG},
          (∀ N, N ∈ s → p x N.1) ∧ y ∈ ⨆ N ∈ s, (N.1 : Submodule (𝓞 I.E) (Fin I.n → I.E)) := by
      funext x
      apply propext
      constructor
      · intro hy
        obtain ⟨s, hs, hys⟩ := Submodule.mem_sSup_iff_exists_finset.1 hy
        classical
        refine ⟨s.subtype (· ∈ {N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG}), fun N hN => hs (Finset.mem_subtype.1 hN), ?_⟩
        refine (iSup₂_le fun i hi => ?_ : ⨆ i ∈ s, i ≤ _) hys
        exact le_iSup₂_of_le (⟨i, hfg x i (hs hi)⟩ : ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG})
          (Finset.mem_subtype.2 hi) le_rfl
      · rintro ⟨s, hs, hys⟩
        exact (iSup₂_le fun N hN => le_sSup (hs N hN) : _ ≤ sSup {N | p x N}) hys
    rw [e]
    refine Measurable.exists fun s => Measurable.and ?_ measurable_const
    exact Measurable.forall fun N => Measurable.imp measurable_const (measurableSet_setOfPred.1 (hp N.1 N.2))
  have e2 : {x : I.GA | S = sSup {N | p x N}} = {x | ∀ y, (y ∈ S ↔ y ∈ sSup {N | p x N})} := by
    ext x
    exact SetLike.ext_iff
  rw [e2]
  exact measurableSet_setOfPred.2 (Measurable.forall fun y => measurable_const.iff (hmem y))
end GlobalTheory.FlagMeas
