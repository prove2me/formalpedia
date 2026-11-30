-- Prove2me | solution 1 for GlobalTheory.CongTop.top_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:04.513832+00:00
-- url     : https://prove2.me/submissions/e3f52984-cd5a-43f1-b97e-cc5ca14c0501

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Theorems.hex_61.hex_d8.Thm_GlobalTheory_CongTop_isOpen_cong
import Theorems.hex_10.hex_84.Thm_GlobalTheory_CongTop_eventually_cong_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} [CommRing S] [Algebra S A]
variable [TopologicalSpace A] [IsTopologicalRing A]
namespace GlobalTheory.CongTop
theorem _root_.solution {Λ : Submodule S (n → A)} (ho : IsOpen (Λ : Set (n → A)))
    (hc : IsCompact (Λ : Set (n → A))) (u : Aˣ) (hu : ∀ j, (Pi.single j (u : A) : n → A) ∈ Λ)
    (hun : ∀ g : ℕ, 1 ≤ g → IsUnit (g : A)) (h0 : ∀ W ∈ 𝓝 (0 : A), ∃ g : ℕ, 1 ≤ g ∧ (g : A) ∈ W)
    (U : Subgroup (GL n A)) (t : TopologicalSpace U) (ht : @IsTopologicalGroup U t _)
    (h1 : ∀ g : ℕ, 1 ≤ g → IsOpen[t] {x : U | (x : GL n A) ∈ cong Λ g})
    (h2 : ∀ W ∈ @nhds U t 1, ∃ g : ℕ, 1 ≤ g ∧ {x : U | (x : GL n A) ∈ cong Λ g} ⊆ W) :
    t = instTopologicalSpaceSubtype := by
  refine @IsTopologicalGroup.ext U _ t instTopologicalSpaceSubtype ht
    (Subgroup.instIsTopologicalGroupSubtypeMem U) (le_antisymm ?_ ?_)
  · intro W hW
    obtain ⟨V, hV, hVW⟩ := (mem_nhds_subtype _ _ _).1 hW
    obtain ⟨g, hg, hgV⟩ := h0 _ (eventually_cong_subset hc u hu hV)
    exact mem_of_superset (@IsOpen.mem_nhds _ t _ _ (h1 g hg) (one_mem (cong Λ g))) fun x hx => hVW (hgV hx)
  · intro W hW
    obtain ⟨g, hg, hgW⟩ := h2 W hW
    exact (mem_nhds_subtype _ _ _).2 ⟨_, (isOpen_cong ho hc (hun g hg)).mem_nhds (one_mem (cong Λ g)), hgW⟩
end GlobalTheory.CongTop
