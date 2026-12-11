-- Prove2me | solution 1 for GlobalTheory.T.exists_fundamental_set_measure_realSU_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:02:19.932761+00:00
-- url     : https://prove2.me/submissions/9cca3fd9-ac21-411e-a692-af4f6456ac19

import Mathlib
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalSetMeasureRealSUStabilizer
import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_4f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalSetMeasureRealSUStabilizerStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_0c.hex_66.Thm_GlobalTheory_CovTop_VolUp_exists_measurableSet_reps_covolume
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Γ : Subgroup (GL (Fin r) E)) (ν : Measure (realSU Ψ G)) [ν.IsMulLeftInvariant], (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → Λ.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → (∀ γ ∈ Γ, IsUStab G Λ γ) → ∃ S : Set (realSU Ψ G), MeasurableSet S ∧ ν S = covolume (inReal Ψ G Γ) (realSU Ψ G) ν ∧ ∀ s : realSU Ψ G, ∃ δ ∈ Γ, ∃ hδ : embGL Ψ r δ ∈ realSU Ψ G, (⟨embGL Ψ r δ, hδ⟩ : realSU Ψ G) * s ∈ S := by
  first | exact @GlobalTheory.CovTop.VolUp.exists_measurableSet_reps_covolume | exact GlobalTheory.CovTop.VolUp.exists_measurableSet_reps_covolume | (intros; apply GlobalTheory.CovTop.VolUp.exists_measurableSet_reps_covolume <;> assumption)
end _root_.GlobalTheory.T
