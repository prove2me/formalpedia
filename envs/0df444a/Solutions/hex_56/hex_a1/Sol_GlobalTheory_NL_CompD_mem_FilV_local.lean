-- Prove2me | solution 1 for GlobalTheory.NL.CompD.mem_FilV_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:43.439162+00:00
-- url     : https://prove2.me/submissions/17ad8bfb-21c5-4aa3-80c2-bfe3b0a8fb5a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
import Theorems.hex_07.hex_d4.Thm_GlobalTheory_NL_CompD_exists_factor
import Theorems.hex_ce.hex_19.Thm_GlobalTheory_NL_CompD_mem_FilV_of_comp
import Theorems.hex_96.hex_1b.Thm_GlobalTheory_NL_CompD_om_mul_mem_Fil
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
theorem solution [IsDomain P.R.BdR] (K LL : FinExt l) (T : Lt K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (a : ℤ)
    (y : T.V ⊗[ℚ_[l]] P.R.BdR) (hy : y ∈ DdRE (P.PD K) T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) :
    y ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hE := AlgHom.card ℚ_[l] ↥LL.1 (Om l)
  obtain ⟨σ₀, hσ₀⟩ := exists_factor hE ι
  refine mem_FilV_of_comp (P.PD K) T hE τ ι a (om_mul_mem_Fil _ K a) (fun σ hσ => ?_) y hy h
  obtain ⟨g, hg⟩ := exists_conj K LL τ σ₀ σ (fun k => (algebraMap (Om l) P.R.BdR).injective
    (by rw [← hσ₀, hι]; rfl)) hσ
  exact ⟨g, fun c => by rw [P.PD_actdR, hσ₀, P.actQdR_Om, hg]⟩
