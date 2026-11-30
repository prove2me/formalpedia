-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.exists_locBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:01:24.296501+00:00
-- url     : https://prove2.me/submissions/5dd12534-6e05-4358-9ef9-a4a74348e3f9

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_9b.hex_f4.Thm_GlobalTheory_PlaceBridge_exists_embedding
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_PlaceBridge_finiteDimensional_adjoin_range
import Theorems.hex_70.hex_26.Thm_GlobalTheory_PlaceBridge_adjoin_range_subset_closure
import Theorems.hex_46.hex_52.Thm_GlobalTheory_PlaceBridge_exists_mulEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PlaceBridge
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), w ∈ placesOver E l → IsPlaceOver A w → ∃ (j : Ω →+* Loc.Om l) (L0 : Loc.FinExt l), (∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) ∧ ∀ LL : Loc.FinExt l, L0.1 ≤ LL.1 → ∃ Bw : LocBridge l E Ω (Dec (F := E) A) ↥(Loc.OL LL), Bw.j = j ∧ Bw.LL = LL ∧ (Bw.Kw.1 = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x))) ∧ ∀ x : ↥(Loc.OL LL), ((Bw.toLL x : ↥Bw.LL.1) : Loc.Om l) = ((x : ↥LL.1) : Loc.Om l) := by
  intro l _ E Ω _ _ _ _ _ w A hw hA
  obtain ⟨j, hj⟩ := exists_embedding E Ω w A hw hA
  let K : Loc.FinExt l := ⟨IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x)),
    finiteDimensional_adjoin_range (j.comp (algebraMap E Ω))⟩
  have := K.2
  obtain ⟨e, he, he', hec⟩ := exists_mulEquiv (E := E) hj K rfl
  refine ⟨j, ⟨IntermediateField.normalClosure ℚ_[l] K.1 (PadicAlgCl l), inferInstance⟩, hj, fun LL hLL => ?_⟩
  exact ⟨{
    Kw := K
    j := j
    j_E := fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
    j_dense := adjoin_range_subset_closure (j.comp (algebraMap E Ω))
    e := e
    e_cont := he
    e_symm_cont := he'
    e_comm := hec
    LL := LL
    LL_split := fun τ x => hLL (AlgHom.fieldRange_le_normalClosure τ ⟨x, rfl⟩)
    eO := RingEquiv.refl _
    eO_alg := fun _ => rfl
    eO_cont := continuous_id
    eO_symm_cont := continuous_id }, rfl, rfl, rfl, fun _ => rfl⟩
end GlobalTheory.PlaceBridge
