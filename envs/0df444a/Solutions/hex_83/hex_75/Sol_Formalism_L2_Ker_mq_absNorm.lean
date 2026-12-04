-- Prove2me | solution 1 for Formalism.L2.Ker.mq_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:20:23.148199+00:00
-- url     : https://prove2.me/submissions/4dc013fb-fd6a-487a-8faf-1bc79da2116c

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Theorems.hex_10.hex_45.Thm_Formalism_L2_Ker_mq_finrank
import Theorems.hex_5c.hex_60.Thm_Formalism_L2_Ker_mq_nat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (h2 : Module.finrank F E = 2) {v : HeightOneSpectrum (𝓞 F)} {P P' : HeightOneSpectrum (𝓞 E)}
    (hv : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal = P.asIdeal * P'.asIdeal) (hq : (Ideal.absNorm v.asIdeal).Prime) :
    Ideal.absNorm P.asIdeal = Ideal.absNorm v.asIdeal := by
  have h := Ideal.absNorm_algebraMap (𝓞 F) (𝓞 E) v.asIdeal
  rw [hv, map_mul, mq_finrank, h2] at h
  exact mq_nat hq h (fun h1 => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1)) (fun h1 => P'.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1))
end Formalism.L2.Ker
