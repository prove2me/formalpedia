-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.cf_datum_of_copies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:54:16.647691+00:00
-- url     : https://prove2.me/submissions/7e03044e-3425-4f86-a702-81a3da4a609a

import Definitions.hex_5a.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CompactIsDSUniqueOfCas
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_ac.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_Arbitrary
import Definitions.hex_00.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_IsDSSigLam
import Definitions.hex_82.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamMemLpOfNe
import Definitions.hex_a9.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FormulaF
import Definitions.hex_5a.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FormulaFA
import Definitions.hex_8e.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamKTypeBounds
import Definitions.hex_bd.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsEquiv
import Definitions.hex_ff.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataClosGenEqTop
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_42.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidUniversal
import Definitions.hex_de.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidOrth
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Definitions.hex_f4.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_ClosGenStable
import Definitions.hex_fd.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_MultOne
import Definitions.hex_56.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsLowK
import Definitions.hex_e0.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsKfin
import Definitions.hex_1e.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsAdm
import Definitions.hex_2f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamEquivData
import Definitions.hex_94.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_CasOnSmoothOfCopies
import Theorems.hex_29.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_closGen_eq_top
import Theorems.hex_42.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_closGen_eq_top
import Theorems.hex_9d.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_exists_datum_of_isKTypeOf
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hDS : Formalism.MainNotions.S.IsDS ε lam σ) (hgap : StdGap ε lam) (hcV : CasOnCopies ε lam σ) :
    ∃ V : Submodule ℂ (smD ε σ), IsKIrrHW ε (smE ε σ) (lowK ε lam) V ∧ V ≠ ⊥ ∧
      (∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) ∧
      (∀ v ∈ V, casimir (smE ε σ) v = (casVal lam : ℂ) • v) ∧ closGen (smE ε σ) V = ⊤ := by
  have hσ : IsURepOn (UJset ε) σ := hDS.2.2.1
  obtain ⟨S, hS⟩ := hDS.2.2.2.2.2.1
  obtain ⟨V, hV, hV0, hVK, -⟩ := exists_datum_of_isKTypeOf hσ hS
  have hV' : IsKIrrHW ε (smE ε σ) (lowK ε lam) V := hV
  have hD := isDerivedOn_smE hσ
  have hc := hcV V hV' hVK
  exact ⟨V, hV', hV0, hVK, hc, data_closGen_eq_top hgap hσ hD hV' hc hVK hDS.2.2.2.1 hV0⟩
end ReciprocityTheory.ChartRestriction.DS.G2
