-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GFac.herm_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:22.246647+00:00
-- url     : https://prove2.me/submissions/843b7695-6447-4e6c-bf69-f55decdb9f82

import Definitions.hex_d5.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MeasurableSetUH
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlace
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
import Theorems.hex_30.hex_97.Thm_PositivityTheory_SiegelWeilFormula_GFac_algebraMap_mem_intE
import Theorems.hex_eb.hex_4b.Thm_PositivityTheory_SiegelWeilFormula_GFac_diag_eq_halfTrace
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GFac
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {d M n : ℕ} (bs : Module.Basis (Fin d) F E)
    (J : Matrix (Fin M) (Fin M) E) (T : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) (hv : Good σ bs J T v)
    {m : ℕ} (b : HermR (Fv F v) σ m) (hb : b ∈ latH σ bs v m) (i j : Fin m) :
    (b : Matrix (Fin m) (Fin m) (Fv F v ⊗[F] E)) i j ∈ intE bs v := by
  have hsym : ∀ a c, sigR (Fv F v) σ ((b : Matrix (Fin m) (Fin m) (Fv F v ⊗[F] E)) c a) =
      (b : Matrix (Fin m) (Fin m) (Fv F v ⊗[F] E)) a c := b.2
  rcases lt_trichotomy i j with h | h | h
  · exact hb.2 i j h
  · subst h
    rw [diag_eq_halfTrace σ hCM v _ (hsym i i)]
    exact algebraMap_mem_intE bs v hv.one (hb.1 i)
  · rw [← hsym i j]
    exact hv.sig _ (hb.2 j i h)
end PositivityTheory.SiegelWeilFormula.GFac
