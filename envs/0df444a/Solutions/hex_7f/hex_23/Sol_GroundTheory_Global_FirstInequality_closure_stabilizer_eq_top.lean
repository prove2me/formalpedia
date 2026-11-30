-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.closure_stabilizer_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:38:55.453233+00:00
-- url     : https://prove2.me/submissions/5606735f-7747-4a4c-b48c-8e24d09c3d0e

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Theorems.hex_b6.hex_9c.Thm_GroundTheory_Global_splitsCompletely_fixedField_of_stabilizer_le
import Theorems.hex_af.hex_6a.Thm_GroundTheory_Global_below_smul
import Theorems.hex_3a.hex_20.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
namespace FirstInequality
theorem _root_.solution (hFI : FirstInequality.{u})
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) :
    Subgroup.closure (⋃ (w : HeightOneSpectrum (𝓞 L)) (_ : below K w ∉ T),
      (MulAction.stabilizer Gal(L/K) w.asIdeal : Set Gal(L/K))) = ⊤ := by
  set S : Set Gal(L/K) := ⋃ (w : HeightOneSpectrum (𝓞 L)) (_ : below K w ∉ T),
    (MulAction.stabilizer Gal(L/K) w.asIdeal : Set Gal(L/K)) with hS
  set H := Subgroup.closure S
  have hconj : ∀ g : Gal(L/K), (MulAut.conj g).toMonoidHom '' S ⊆ S := by
    rintro g _ ⟨σ, hσ, rfl⟩
    obtain ⟨w, hw, hσ⟩ := Set.mem_iUnion₂.1 hσ
    refine Set.mem_iUnion₂.2 ⟨g • w, by rwa [below_smul], ?_⟩
    have hσ' : σ • w.asIdeal = w.asIdeal := hσ
    change (g * σ * g⁻¹) • (g • w).asIdeal = (g • w).asIdeal
    rw [smul_asIdeal, mul_smul, mul_smul, inv_smul_smul, hσ']
  have hH : H.Normal := ⟨fun n hn g ↦ by
    have : (MulAut.conj g).toMonoidHom n ∈ H.map (MulAut.conj g).toMonoidHom := ⟨n, hn, rfl⟩
    rw [MonoidHom.map_closure] at this
    exact Subgroup.closure_mono (hconj g) this⟩
  have hsplit : ∀ v ∉ T, SplitsCompletely (fixedField H) v := fun v hv ↦
    splitsCompletely_fixedField_of_stabilizer_le H v fun w hw _ hσ ↦
      Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨w, by rwa [(below_eq_iff w v).2 hw], hσ⟩)
  have h1 := hFI.finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
    (L := fixedField H) hT hsplit
  rw [IntermediateField.finrank_eq_one_iff] at h1
  rw [← fixingSubgroup_fixedField H, h1, fixingSubgroup_bot]
end FirstInequality
end GroundTheory.Global
