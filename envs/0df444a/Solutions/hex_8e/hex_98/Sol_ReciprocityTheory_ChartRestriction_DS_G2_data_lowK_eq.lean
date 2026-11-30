-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.data_lowK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:10.252398+00:00
-- url     : https://prove2.me/submissions/b2d47c77-9abf-44ce-a587-b4ac0b8be6e7

import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_e0.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsKfin
import Definitions.hex_ff.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataClosGenEqTop
import Definitions.hex_42.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidUniversal
import Definitions.hex_de.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidOrth
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Definitions.hex_f4.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_ClosGenStable
import Definitions.hex_fd.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_MultOne
import Definitions.hex_56.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsLowK
import Theorems.hex_bf.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_isKTypeOf
import Theorems.hex_4c.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_kfin_le
import Theorems.hex_73.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_G2_k_highest_weight_layer_decomp
import Theorems.hex_1b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_data_isKTypeOf
import Theorems.hex_34.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_kfin_le
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_a2.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_k_highest_weight_layer_decomp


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
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hgap : StdGap ε lam) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (S : Submodule ℂ H) (hS : S ≤ closGen E V)
    (hST : Formalism.MainNotions.S.IsKTypeOf ε σ (lowK ε lam) S) : S = V.map D.subtype := by
  have hE : IsGlRep E := hD.glRep
  have hU : IsInfUnitary ε E := ReciprocityTheory.ChartRestriction.DS.isInfUnitary_of_isDerivedOn hσ hD
  obtain ⟨hmono, h, hh, hbig⟩ := hgap
  have hSf : FiniteDimensional ℂ S := hST.1
  have hSK : ∀ k ∈ Kset ε, ∀ x ∈ S, σ k x ∈ S := hST.2.1
  have hSgen : S ≤ (genSub E V).map D.subtype :=
    ReciprocityTheory.ChartRestriction.DS.G2.data_kfin_le ⟨hmono, h, hh, hbig⟩ hσ hD hV hc hVK S hS hSf hSK
  have hSD : S ≤ D := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hSgen hx
    exact y.2
  obtain ⟨w, hwS, hw0, hwK⟩ := ReciprocityTheory.ChartRestriction.DS.exists_isKHWVec_of_isKTypeOf hσ hD hST hSD
  have hwG : w ∈ genSub E V := by
    obtain ⟨y, hy, hyw⟩ := hSgen hwS
    have : y = w := Subtype.ext hyw
    exact this ▸ hy
  obtain ⟨w₀, hw₀V, -, m, ws, hwsum, hws⟩ :=
    ReciprocityTheory.ChartRestriction.DS.G2.k_highest_weight_layer_decomp hE hU hV hc hmono hh hbig hwG hwK
  have hz : ∀ j, ws j = 0 := by
    intro j
    by_contra hne
    obtain ⟨-, hpos, hle⟩ := (hws j).2 hne
    have : (0:ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hwV : w ∈ V := by
    rw [hwsum, Finset.sum_eq_zero (fun j _ => hz j), add_zero]
    exact hw₀V
  have hVT := ReciprocityTheory.ChartRestriction.DS.G2.data_isKTypeOf ⟨hmono, h, hh, hbig⟩ hσ hD hV hc hVK
  have hwVm : (w : H) ∈ V.map D.subtype := ⟨w, hwV, rfl⟩
  have hwne : (w : H) ≠ 0 := fun h0 => hw0 (Submodule.coe_eq_zero.1 h0)
  have hinf : S ⊓ V.map D.subtype = S := by
    rcases hST.2.2.1 (S ⊓ V.map D.subtype) inf_le_left
      (fun g hg v hv => ⟨hST.2.1 g hg v hv.1, hVT.2.1 g hg v hv.2⟩) with h0 | h1
    · exfalso
      apply hwne
      have hm : (w : H) ∈ S ⊓ V.map D.subtype := ⟨hwS, hwVm⟩
      rw [h0] at hm
      exact (Submodule.mem_bot ℂ).1 hm
    · exact h1
  have hSV : S ≤ V.map D.subtype := by
    rw [← hinf]
    exact inf_le_right
  rcases hVT.2.2.1 S hSV hST.2.1 with h0 | h1
  · exfalso
    apply hwne
    rw [h0] at hwS
    exact (Submodule.mem_bot ℂ).1 hwS
  · exact h1
end ReciprocityTheory.ChartRestriction.DS.G2
