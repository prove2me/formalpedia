-- Prove2me | solution 1 for GlobalTheory.FockDegFin.span_actsD_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:27.390211+00:00
-- url     : https://prove2.me/submissions/636b01ae-7d82-442a-92a7-17b2c30f067e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeFiniteSpan
import Definitions.hex_97.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianSpanFiniteDimensionalStatement
import Definitions.hex_db.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensional
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e0.hex_bf.Thm_GlobalTheory_HeisDerivSpan_heisLine_deriv_finite_span
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FockDegFin
namespace GlobalTheory.FockDegFin
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (N : Submodule ℂ (SInf F (Fin n × Fin d))) [FiniteDimensional ℂ N] :
    FiniteDimensional ℂ (Submodule.span ℂ {f₁ : SInf F (Fin n × Fin d) |
      ∃ u, At (evI F) u ∧ ∃ f ∈ N, ActsD (evI F) (M.heisLine ψ u) f f₁}) := by
  obtain ⟨m, L, hL⟩ := GlobalTheory.HeisDerivSpan.heisLine_deriv_finite_span F E σ n d X W M ψ hψ
  have hle : Submodule.span ℂ {f₁ : SInf F (Fin n × Fin d) |
      ∃ u, At (evI F) u ∧ ∃ f ∈ N, ActsD (evI F) (M.heisLine ψ u) f f₁} ≤ ⨆ i, N.map (L i) := by
    refine Submodule.span_le.2 ?_
    rintro f₁ ⟨u, hu, f, hf, hd⟩
    obtain ⟨D, hD, hDs⟩ := hL u hu
    rw [(hD f f₁).1 hd]
    refine Submodule.span_le.2 ?_ (hDs f)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨f, hf, rfl⟩
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.FockDegFin
