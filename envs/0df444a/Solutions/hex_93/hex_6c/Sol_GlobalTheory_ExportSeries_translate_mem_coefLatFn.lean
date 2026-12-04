-- Prove2me | solution 1 for GlobalTheory.ExportSeries.translate_mem_coefLatFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:57:46.848724+00:00
-- url     : https://prove2.me/submissions/de156f0f-2119-40f4-8145-d75f7603cc89

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Theorems.hex_78.hex_ec.Thm_GlobalTheory_ExportSeries_coefFn_rhoVr
import Theorems.hex_cb.hex_97.Thm_GlobalTheory_ExportSeries_nabAtr_of_mem_iff
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
variable {K : Type} [Field K] (σ : K →+* ℂ)
variable [NumberField K] (emb : D.what₂.Tau → (D.host.E →+* K)) (O : Subring ℂ)
variable {σ emb O}
namespace GlobalTheory.ExportSeries
theorem _root_.solution (hemb : ∀ τ, σ.comp (emb τ) = tauE D τ) (lam : D.what₂.Tau → DomWeight n)
    (γ : GL (Fin n) D.host.E) {M M' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (hM : ∀ x, x ∈ M' ↔ (γ⁻¹).val *ᵥ x ∈ M) {φ : GLR D n → ℂ} (h : φ ∈ coefLatFn σ emb O lam M) :
    (fun x => φ ((embGL (tauE D) γ)⁻¹ * x)) ∈ coefLatFn σ emb O lam M' := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨F, hF, rfl⟩ := h
    refine Submodule.subset_span ⟨rhoVr emb lam γ F, ?_, funext fun x => (coefFn_rhoVr σ hemb lam γ F x).symm⟩
    rw [nabAtr_of_mem_iff lam γ hM]
    exact Submodule.mem_map_of_mem hF
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c _ _ h1 => exact Submodule.smul_mem _ c h1
end GlobalTheory.ExportSeries
