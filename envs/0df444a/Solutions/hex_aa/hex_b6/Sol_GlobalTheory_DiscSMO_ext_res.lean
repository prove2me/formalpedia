-- Prove2me | solution 1 for GlobalTheory.DiscSMO.ext_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:46:20.907006+00:00
-- url     : https://prove2.me/submissions/a8143928-1a7a-4c9a-a025-391c113033ca

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOneStatement
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.DiscSMO
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a c N : ℕ} {n : Fin c → ℕ}
  {π π' : ∀ i, CuspSub E (n i)}
variable {h : ∑ i, n i = N}
namespace GlobalTheory.DiscSMO
theorem _root_.solution {f f' : GA E N → ℂ} (hf : ∀ u ∈ unipRad (Ad E) (stdBlocks n h), ∀ x, f (u * x) = f x)
    (hf' : ∀ u ∈ unipRad (Ad E) (stdBlocks n h), ∀ x, f' (u * x) = f' x)
    (e : ∀ y ∈ cptFin E N, res h y f = res h y f') : f = f' := funext fun x => by
  obtain ⟨⟨m, y⟩, hy, v, hv, rfl⟩ := exists_iw h x
  rw [mul_assoc, hf v hv, hf' v hv]
  exact congrFun (e y hy) m
end GlobalTheory.DiscSMO
