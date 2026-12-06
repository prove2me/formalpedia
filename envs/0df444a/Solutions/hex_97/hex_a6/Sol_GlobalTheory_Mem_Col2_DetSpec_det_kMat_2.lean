-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DetSpec.det_kMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:33.036408+00:00
-- url     : https://prove2.me/submissions/f3266023-04e5-456e-96d1-8c8a2ea384ab

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Theorems.hex_23.hex_28.Thm_GlobalTheory_Mem_Col2_DetSpec_mul_kMat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (g : GL (Fin n) (AfE F E)) (f : Sp E n ≃ₗ[E] Sp E n) :
    adAt F P (g : Matrix (Fin n) (Fin n) (AfE F E)).det * (kMat P g f).det = algebraMap E _ (dt f) := by
  rw [RingHom.map_det, ← Matrix.det_mul, mul_kMat, ← RingHom.map_det, LinearMap.det_toMatrix', CharValCompare.dt_eq]
end GlobalTheory.Mem.Col2.DetSpec
