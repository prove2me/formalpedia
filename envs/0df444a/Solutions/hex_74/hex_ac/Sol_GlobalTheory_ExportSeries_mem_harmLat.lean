-- Prove2me | solution 1 for GlobalTheory.ExportSeries.mem_harmLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:14.625919+00:00
-- url     : https://prove2.me/submissions/e937a8f3-b6e3-4449-a2fc-90f65d56facd

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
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
namespace GlobalTheory.ExportSeries
theorem _root_.solution {w : Weight D n} {B : GLR D n} {M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {P : PolF D m n} :
    P ∈ harmLat σ emb O m w B M ↔ P ∈ harm m w B ∧ harmFn m w B P ∈ coefLatFn σ emb O w.lam M := Iff.rfl
end GlobalTheory.ExportSeries
