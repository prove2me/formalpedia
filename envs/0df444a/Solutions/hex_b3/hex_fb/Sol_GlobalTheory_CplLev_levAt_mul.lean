-- Prove2me | solution 1 for GlobalTheory.CplLev.levAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:41.959877+00:00
-- url     : https://prove2.me/submissions/6f008f58-6210-408d-82ee-9b50dad0fe64

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOneStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FieldIsoMatrixCongruenceAutomorphismCongruenceStatement
import Definitions.hex_9e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepChartLevelAtBadPrimes
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplLev
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.CplLev
theorem _root_.solution {n : ℕ} {Λ : LevFam X.E X.K n Pr.vGs} {Θ : LevQFam X.E X.K n (QE sel (mu : Chr X.F X.E X.K))} {P : rowSG Pr sel mu}
    {κ κ₂ : GLint X.E n P.1} {c c₂ : X.Kˣ} (h : LevAt Λ Θ P κ c) (h₂ : LevAt Λ Θ P κ₂ c₂) : LevAt Λ Θ P (κ * κ₂) (c * c₂) := by
  refine ⟨fun hP => ?_, fun hQ hP => ?_⟩
  · obtain ⟨h1, e1⟩ := h.1 hP
    obtain ⟨h2, e2⟩ := h₂.1 hP
    refine ⟨by rw [map_mul]; exact mul_mem h1 h2, ?_⟩
    rw [e1, e2, ← map_mul]
    exact congrArg _ (Subtype.ext (map_mul _ _ _).symm)
  · obtain ⟨h1, e1⟩ := h.2 hQ hP
    obtain ⟨h2, e2⟩ := h₂.2 hQ hP
    exact ⟨mul_mem h1 h2, by rw [e1, e2, ← map_mul]; rfl⟩
end GlobalTheory.CplLev
