-- Prove2me | solution 1 for Formalism.L2.Ker.mq_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:33.01503+00:00
-- url     : https://prove2.me/submissions/e9356779-20b3-4ac2-a091-477b5950c187

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_91.hex_45.Thm_Formalism_L2_Ker_qe_sup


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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {P P' : HeightOneSpectrum (𝓞 E)} (hne : P ≠ P')
    (hv : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal = P.asIdeal * P'.asIdeal) {q : 𝓞 F} (hq : q ∈ v.asIdeal) (hq2 : q ∉ v.asIdeal ^ 2) :
    algebraMap (𝓞 F) (𝓞 E) q ∉ P.asIdeal ^ 2 := by
  intro hc
  have hs := qe_sup v q hq hq2
  have h1 : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal ≤ P.asIdeal ^ 2 := by
    rw [← hs, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow, hv]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 hc) ?_
    rw [mul_pow]
    exact (Ideal.mul_le_left : P.asIdeal ^ 2 * P'.asIdeal ^ 2 ≤ P.asIdeal ^ 2)
  rw [hv, pow_two] at h1
  have h3 : P.asIdeal * P.asIdeal ∣ P.asIdeal * P'.asIdeal := Ideal.dvd_iff_le.2 h1
  have h4 : P.asIdeal ∣ P'.asIdeal := (mul_dvd_mul_iff_left P.ne_bot).1 h3
  exact hne (HeightOneSpectrum.ext (P'.isMaximal.eq_of_le P.isPrime.ne_top (Ideal.dvd_iff_le.1 h4)).symm)
end Formalism.L2.Ker
