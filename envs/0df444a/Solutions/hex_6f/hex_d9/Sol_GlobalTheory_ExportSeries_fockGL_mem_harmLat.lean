-- Prove2me | solution 1 for GlobalTheory.ExportSeries.fockGL_mem_harmLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:13.685732+00:00
-- url     : https://prove2.me/submissions/eb133114-4689-45f6-bddf-98730b0a2ce6

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Theorems.hex_ec.hex_95.Thm_GlobalTheory_ExportSeries_fockGL_mem_harm
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_ExportSeries_harmFn_fockGL
import Theorems.hex_74.hex_ac.Thm_GlobalTheory_ExportSeries_mem_harmLat
import Theorems.hex_93.hex_6c.Thm_GlobalTheory_ExportSeries_translate_mem_coefLatFn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
theorem _root_.solution (hemb : ∀ τ, σ.comp (emb τ) = tauE D τ) (w : Weight D n) (B : GLR D n) (γ : GL (Fin n) D.host.E)
    {M M' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (hM : ∀ x, x ∈ M' ↔ (γ⁻¹).val *ᵥ x ∈ M)
    {P : PolF D m n} (h : P ∈ harmLat σ emb O m w B M) :
    fockGL m w B (embGL (tauE D) γ) P ∈ harmLat σ emb O m w B M' := by
  rw [mem_harmLat] at h ⊢
  refine ⟨fockGL_mem_harm w B _ h.1, ?_⟩
  rw [show harmFn m w B (fockGL m w B (embGL (tauE D) γ) P) = fun x => harmFn m w B P ((embGL (tauE D) γ)⁻¹ * x) from
    funext fun x => harmFn_fockGL w B _ x P]
  exact translate_mem_coefLatFn hemb w.lam γ hM h.2
end GlobalTheory.ExportSeries
