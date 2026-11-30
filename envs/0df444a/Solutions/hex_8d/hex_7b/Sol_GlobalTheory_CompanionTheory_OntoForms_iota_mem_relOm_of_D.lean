-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm_of_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:00.815042+00:00
-- url     : https://prove2.me/submissions/ff261790-6b26-4f5c-93ce-4e6128ec09bd

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_8d.hex_23.Thm_GlobalTheory_CompanionTheory_OntoForms_mem_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution (I : Ideal A) {i : A} (hi : i ∈ I) (k : Fin a) (v : Fin a → Ω[A⁄K])
    (hv : v k = KaehlerDifferential.D K A i) : ιMulti A a v ∈ relOm K I a := by
  refine mem_of_span (ιMulti A a (M := Ω[A⁄K])).toMultilinearMap (relOm K I a)
    (fun j => {x | ∃ g, x = KaehlerDifferential.D K A g ∧ (j = k → g = i)})
    (Finset.univ.erase k) (fun j hj => ?_) (fun v hv => ?_) v (fun j hj => ?_)
  · have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have : {x | ∃ g, x = KaehlerDifferential.D K A g ∧ (j = k → g = i)} =
        Set.range (KaehlerDifferential.D K A) := by
      ext x
      constructor
      · rintro ⟨g, rfl, -⟩; exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨g, rfl, fun h => absurd h hjk⟩
    rw [this]
    exact KaehlerDifferential.span_range_derivation K A
  · choose g hg hg' using hv
    have hv' : v = fun k => KaehlerDifferential.D K A (g k) := funext hg
    subst hv'
    exact Submodule.subset_span ⟨1, g, Or.inr ⟨k, by rw [hg' k rfl]; exact hi⟩, by simp [form]⟩
  · have hjk : j = k := by simpa using hj
    subst hjk
    exact ⟨i, hv, fun _ => rfl⟩
end GlobalTheory.CompanionTheory.OntoForms
