-- Prove2me | solution 1 for psi_conductor_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:39.254433+00:00
-- url     : https://prove2.me/submissions/04f8f5bc-6920-43b2-a21f-8e5696f63ae4

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_14.hex_7f.Thm_PsiCondAllPf_unram_of
import Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
theorem _root_.solution : Formalism.L2.SG.Pf.PsiCondAll := by
  intro D X v hv
  have hv' : ((D.host.g 0 : ℕ) : 𝓞 X.B.I.F) * ((D.host.g 1 : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal := by
    rw [← Nat.cast_mul, ← X.g_eq]; exact hv
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal := by
    rcases v.isPrime.mem_or_mem hv' with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  have hun : Algebra.IsUnramifiedAt ℤ v.asIdeal := by
    letI : Algebra X.B.I.F D.host.E := (X.ιE.toRingHom.comp (algebraMap X.B.I.F X.B.I.E)).toAlgebra
    exact PsiCondAllPf.unram_of (D.host.g i) (D.host.g_prime i) v hi
      (Formalism.L2.SG.Pf.TypedLoc.tower_ef X.B.I.F D.host.E (D.host.g_prime i) (D.nd.g_split i) v hi).1
  have hg : v.valuation X.B.I.F ((X.B.g : ℕ) : X.B.I.F) = WithZero.exp (-1 : ℤ) := by
    have h := Formalism.L2.SG.Pf.gUnif_holds X v hv
    have e : ((X.B.g : ℕ) : v.adicCompletion X.B.I.F) =
        (((X.B.g : ℕ) : X.B.I.F) : v.adicCompletion X.B.I.F) := by
      rw [← map_natCast (algebraMap X.B.I.F (v.adicCompletion X.B.I.F))]; rfl
    rwa [e, valuedAdicCompletion_eq_valuation'] at h
  exact PsiCondAllPf.core X.B.I X.psiEf X.psiEf_add X.psiEf_int X.psiEf_rat X.B.g X.ew v
    (Formalism.L2.SG.Pf.TypedLoc.trV_eV X v hv) hg hun
