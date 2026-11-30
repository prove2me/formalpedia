-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.agree_of_mov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:02:22.648891+00:00
-- url     : https://prove2.me/submissions/24a2bda0-33f7-408e-b862-dc4d5f321766

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_5c.hex_56.Thm_GlobalTheory_Ker_MovLev_idem_int
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_Ker_MovLev_hat_int
import Theorems.hex_f2.hex_ae.Thm_GlobalTheory_Ker_MovLev_exists_mul
import Theorems.hex_f3.hex_f3.Thm_GlobalTheory_Ker_MovLev_full_of_mov
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (P : Submonoid (𝓞 D.host.F)) (I : Ideal (𝓞 D.host.F))
    (hP : ∀ v : HeightOneSpectrum (𝓞 D.host.F), ¬ I ≤ v.asIdeal → ∃ s ∈ P, s ∈ v.asIdeal)
    {g : GL (Fin k) (AfE D)} {Λ L : Lt D.host.E k} (hΛ : Λ.FG)
    (hs : Submodule.span D.host.E (Λ : Set (Fin k → D.host.E)) = ⊤) (hL : L.FG) (h : IsMov g.1 Λ L)
    (ht : ∀ u, lf (idem I) • (g.1 *ᵥ u) = lf (idem I) • u) :
    ∃ s ∈ P, (∀ v ∈ L, algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s • v ∈ Λ) ∧
      ∀ v ∈ Λ, algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s • v ∈ L := by
  obtain ⟨s, hsP, h1⟩ := exists_mul P I hP hL hΛ hs fun z hz => by
    obtain ⟨u, hu, rfl⟩ := (h z).1 hz
    have := ht u
    change lf (idem I) • (g.1 *ᵥ u) ∈ _
    rw [this]
    exact hat_int (idem_int I) hu
  obtain ⟨t, htP, h2⟩ := exists_mul P I hP hΛ hL (full_of_mov hΛ hs hL h) fun z hz => by
    change lf (idem I) • z ∈ _
    rw [← ht z]
    exact hat_int (idem_int I) ((h _).2 ⟨z, hz, rfl⟩)
  refine ⟨s * t, mul_mem hsP htP, fun v hv => ?_, fun v hv => ?_⟩
  · rw [map_mul, mul_comm, mul_smul]; exact Λ.smul_mem _ (h1 v hv)
  · rw [map_mul, mul_smul]; exact L.smul_mem _ (h2 v hv)
end GlobalTheory.Ker.MovLev
