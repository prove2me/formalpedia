-- Prove2me | solution 1 for MassDataLevelSSteps.witt_decomposition_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:14:14.228096+00:00
-- url     : https://prove2.me/submissions/2440888b-1b12-48ee-94aa-37cb7ad85f07

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Theorems.hex_c5.hex_34.Thm_MassDataLevelSSteps_localLattice_union
import Theorems.hex_2e.hex_99.Thm_MassDataLevelSSteps_localLattice_le_span
import Theorems.hex_46.hex_1d.Thm_MassDataLevelSSteps_localLattice_le_complement
import Theorems.hex_5e.hex_22.Thm_MassDataLevelSSteps_witt_decomposition_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (v : HeightOneSpectrum (𝓞 F))
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (P : Frame E n r) (hee : ∀ a b, hE σ J (P.e a) (P.e b) = 0)
    (hef : ∀ a b, hE σ J (P.e a) (P.f b) = if a = b then 1 else 0)
    (hfe : ∀ a b, hE σ J (P.f a) (P.e b) = if a = b then 1 else 0)
    (A B C : Set (Fin n → E)) (hA : ∀ x ∈ A, x ∈ Submodule.span E (Set.range P.e))
    (hC : ∀ y ∈ C, y ∈ Submodule.span E (Set.range P.f))
    (hB : ∀ w ∈ B, ∀ a, hE σ J (P.e a) w = 0 ∧ hE σ J (P.f a) w = 0)
    {m x w : Fin n → Fv F v ⊗[F] E} (hm : m ∈ latLoc (E := E) v (A ∪ B ∪ C))
    (hx : x ∈ spanR (F := F) (Fv F v) P.e Set.univ) (hw : WbR (Fv F v) σ J P w) (h : m = x + w) :
    w ∈ latLoc (E := E) v B := by
  rw [localLattice_union, localLattice_union] at hm
  obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
  have ha' := localLattice_le_span v P.e A hA ha
  have hb' := localLattice_le_complement (σ := σ) (J := J) v P B hB hb
  have hc' := localLattice_le_span v P.f C hC hc
  have hwb := witt_decomposition_unique (P := P) (hee := hee) (hef := hef) (hfe := hfe) (hx := hx) (ha := ha')
    (hc := hc') (hw := hw) (hb := hb') (h := h.symm)
  rw [hwb]
  exact hb
end MassDataLevelSSteps
