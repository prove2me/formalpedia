-- Prove2me | solution 1 for GlobalTheory.UnifConj.val_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:14.533585+00:00
-- url     : https://prove2.me/submissions/bbd5f24d-7d92-4024-8402-ea0d844874cb

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_32.hex_0b.Thm_GlobalTheory_UnifConj_val_of_cong
import Theorems.hex_fe.hex_da.Thm_GlobalTheory_UnifConj_iota_toRInt
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_UnifConj_val_le_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_40.Thm_Formalism_UG_P_afsplit_one_apply
import Theorems.hex_80.hex_ce.Thm_Formalism_UG_P_afsplit_sub_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E) (h1 : ∀ x : E, ι (x ⊗ₜ[F] 1) = algebraMap E _ x)
  (h2 : ∀ y, y ∈ RInt F E ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1)
  (h3 : ∀ (v : HeightOneSpectrum (𝓞 F)) (y : (AfE F E)ˣ),
    y ∈ Formalism.L2.DIV.suppAt E v ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ≠ v → ι (y : AfE F E) P = 1)
include h1 h2
namespace GlobalTheory.UnifConj
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (y₀ : RInt F E) (b : 𝓞 E) (hb : b ∈ P.asIdeal)
    (hb2 : b ∉ P.asIdeal ^ 2) (hc : y₀ - toRInt F E b ∈ (P.asIdeal ^ 2).map (toRInt F E))
    (hc' : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → y₀ - 1 ∈ P'.asIdeal.map (toRInt F E)) :
    Valued.v (ι (y₀ : AfE F E) P) = WithZero.exp (-1 : ℤ) ∧
      ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Valued.v (ι (y₀ : AfE F E) Q) = 1 := by
  constructor
  · have := val_le_of_mem ι h1 h2 P 2 _ hc
    rw [AddSubgroupClass.coe_sub, map_sub, afsplit_sub_apply, iota_toRInt ι h1] at this
    exact val_of_cong P _ b hb hb2 this
  · intro Q hQ
    have := val_le_of_mem ι h1 h2 Q 1 _ (by rw [pow_one]; exact hc' Q hQ)
    rw [AddSubgroupClass.coe_sub, map_sub, afsplit_sub_apply, Subring.coe_one, map_one, afsplit_one_apply] at this
    rw [← map_one (Valued.v : Valuation (Q.adicCompletion E) _)]
    refine Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt this ?_)
    rw [map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
end GlobalTheory.UnifConj
