-- Prove2me | solution 1 for GlobalTheory.Ker.HatLat.tens_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:58:35.303466+00:00
-- url     : https://prove2.me/submissions/25900342-2a19-4743-8ae4-91f72423cca4

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HatLat
variable {E : Type} [Field E] [NumberField E] {n r : ℕ} (Λ : Lt E n) (L : Lt E r)
namespace GlobalTheory.Ker.HatLat
theorem _root_.solution (hΛ : Λ.FG) (hL : L.FG) : (tens Λ L).toIntSubmodule.FG := by
  have h := Submodule.FG.map₂ (vecMulVecBilin ℤ ℤ : (Fin n → E) →ₗ[ℤ] (Fin r → E) →ₗ[ℤ] _)
    (hΛ.restrictScalars (R := ℤ)) (hL.restrictScalars (R := ℤ))
  rw [Submodule.map₂_eq_span_image2] at h
  unfold tens
  rw [AddSubgroup.toIntSubmodule_closure]
  have e : {y : Matrix (Fin n) (Fin r) E | ∃ v ∈ Λ, ∃ u ∈ L, y = vecMulVec v u} =
      Set.image2 (fun v u => vecMulVec v u) (Λ : Set (Fin n → E)) (L : Set (Fin r → E)) := by
    ext y
    exact ⟨fun ⟨v, hv, u, hu, e⟩ => ⟨v, hv, u, hu, e.symm⟩, fun ⟨v, hv, u, hu, e⟩ => ⟨v, hv, u, hu, e.symm⟩⟩
  rw [e]
  exact h
end GlobalTheory.Ker.HatLat
