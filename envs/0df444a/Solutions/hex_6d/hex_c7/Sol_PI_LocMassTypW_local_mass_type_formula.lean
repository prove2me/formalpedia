-- Prove2me | solution 1 for PI.LocMassTypW.local_mass_type_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:53:52.221939+00:00
-- url     : https://prove2.me/submissions/29b70734-08c6-46fc-bf7f-c5aec8e8d350

import Definitions.hex_2b.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OrbitMeasure
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Definitions.hex_57.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IndexFormulaOfSplit
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_23.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalLatticeOfGlobal
import Definitions.hex_1c.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitB
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_e1.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalMassTypeOfParts
import Theorems.hex_2d.hex_5e.Thm_LocMassOrdND_nondegenerate_lattice
import Theorems.hex_8c.hex_6a.Thm_PI_LocMassTypU_positivity_of_local_mass
import Theorems.hex_25.hex_32.Thm_PI_LocMassTypU_unitary_local_mass_identity
import Theorems.hex_4e.hex_c0.Thm_PI_LocMassTypW_arith
import Theorems.hex_ec.hex_4b.Thm_PI_LocMassTypW_stabilizer_compact_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution (hOm : StepOm) (hC : StepCT) (hIdx : StepIdx) (hG : LatOfGlob)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))
    {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E)) :
    Formalism.L2.SG.LocVol.TypLocAt σ J ψ v g P P' Λ := by
  intro hStd T T' hP hP' hSD hUn hGL hg hgv hN hEta hκ μG hμG μS hμS hTie μS' hμS' hTie' hPr hPr'
  have hL := hG v Λ hGL
  obtain ⟨κ, hκK, hκc⟩ := hκ
  obtain ⟨μS0, hμS0, hCm, hPU⟩ := hTie
  obtain ⟨μS0', hμS0', hCm', hPU'⟩ := hTie'
  have Fr : LocMassOrdW.FrameHyp σ J ψ v P Λ μG μS μS0 1 :=
    ⟨hStd, ⟨T, hP⟩, hSD, hUn, hμG, hμS, hμS0, hCm, hPU, by rw [one_smul]; exact hPr⟩
  have Fr' : LocMassOrdW.FrameHyp σ J ψ v P' Λ μG μS' μS0' 1 :=
    ⟨hStd, ⟨T', hP'⟩, hSD, hUn, hμG, hμS', hμS0', hCm', hPU', by rw [one_smul]; exact hPr'⟩
  have ha : (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0 := by
    rw [← stabilizer_compact_eq]; exact LocMassOrdND.nondegenerate_lattice σ J ψ v P Λ μG μS μS0 1 Fr hL
  have ha' : (μS0' (stabilizerCompact σ J v Λ P')).toReal ≠ 0 := by
    rw [← stabilizer_compact_eq]; exact LocMassOrdND.nondegenerate_lattice σ J ψ v P' Λ μG μS' μS0' 1 Fr' hL
  have h1 := hC σ J ψ v g P Λ T μG μS μS0 Fr hP hEta hL hg hgv hN ha
  have h2 := hC σ J ψ v g P' Λ T' μG μS' μS0' Fr' hP' hEta hL hg hgv hN ha'
  have h1r := congrArg ENNReal.toReal h1
  have h2r := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul] at h1r h2r
  have hu := PI.LocMassTypU.unitary_local_mass_identity σ J ψ v (r := r) g hStd hg hgv
  rw [hu, h1r, h2r]
  have hM := hOm σ J ψ v g P P' Λ T T' κ μG μS0 μS0' hStd hP hP' hSD hUn hg hgv hN hEta hκK hκc
    hμG hμS0 hCm hμS0' hCm' hPr hPr' hL ha ha'
  have hi := hIdx σ J ψ v g P Λ T μG μS0 hStd hP hSD hUn hg hgv hN hEta hPr hμG hL hμS0 ha
  exact arith _ _ _ _ _ _ _ _ _ _ hM rfl rfl hi ha ha' (PI.LocMassTypU.positivity_of_local_mass σ J ψ v g hStd hg hgv)
end PI.LocMassTypW
