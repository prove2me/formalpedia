-- Prove2me | solution 1 for GlobalTheory.AdelicU.Supp.suppF_iff_of_isPrimeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:09:41.46341+00:00
-- url     : https://prove2.me/submissions/947927e5-8152-4ed7-ae11-aa7ee993f23f

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_6d.hex_9c.Thm_GlobalTheory_AdelicU_Supp_isPlaceIdem_placeIdem
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_AdelicU_Supp_suppF_iff_mem_range
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_AdelicU_Supp_eq_placeIdem_of_isPrimeIdem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult GlobalTheory.IdemModTwo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.AdelicU.Supp
theorem _root_.solution {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : AE D} (h : IsPrimeIdem P e f)
    (hv : P.under (𝓞 D.host.F) = v) (g : GA D V) :
    SuppF V f g ↔ g ∈ (emb D.sp.cm.sig V.gram v).range := by
  rw [eq_placeIdem_of_isPrimeIdem h hv, suppF_iff_mem_range V (isPlaceIdem_placeIdem D v)]
end GlobalTheory.AdelicU.Supp
