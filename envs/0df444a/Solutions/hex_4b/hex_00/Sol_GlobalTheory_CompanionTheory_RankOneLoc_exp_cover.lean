-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankOneLoc.exp_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:11:50.144278+00:00
-- url     : https://prove2.me/submissions/0cb8a55a-f1dc-44f2-81f3-819716bc4287

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {J : Matrix (Fin 1) (Fin 1) E} {b2 : Module.Basis (Fin 2) F E} {δ : E} {D j₀ : F}
  {v : HeightOneSpectrum (𝓞 F)}
  {m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
  {L : Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
namespace GlobalTheory.CompanionTheory.RankOneLoc
theorem _root_.solution {V W : WithZero (Multiplicative ℤ)} {k : ℕ} (hV : V ≤ 1) (hW : W ≤ 1)
    (h : V * W = WithZero.exp (-(k : ℤ))) :
    ∃ i ∈ Finset.range (k + 1), V ≤ WithZero.exp (-(i : ℤ)) ∧ W ≤ WithZero.exp (-((k - i : ℕ) : ℤ)) := by
  have hV0 : V ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact WithZero.exp_ne_zero h.symm
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact WithZero.exp_ne_zero h.symm
  obtain ⟨e, rfl⟩ : ∃ e, V = WithZero.exp e := ⟨_, (WithZero.exp_log hV0).symm⟩
  obtain ⟨f, rfl⟩ : ∃ f, W = WithZero.exp f := ⟨_, (WithZero.exp_log hW0).symm⟩
  rw [← WithZero.exp_add, WithZero.exp_inj] at h
  have he : e ≤ 0 := by
    have : WithZero.exp e ≤ WithZero.exp 0 := hV
    exact WithZero.exp_le_exp.1 this
  have hf : f ≤ 0 := by
    have : WithZero.exp f ≤ WithZero.exp 0 := hW
    exact WithZero.exp_le_exp.1 this
  refine ⟨(-e).toNat, ?_, ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · rw [WithZero.exp_le_exp]
    omega
  · rw [WithZero.exp_le_exp]
    omega
end GlobalTheory.CompanionTheory.RankOneLoc
