-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.tensFrom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:29:10.917453+00:00
-- url     : https://prove2.me/submissions/aac320eb-1b52-4263-abb7-5b7bd9e54672

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E F' E' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [CommRing E] [Algebra F E]
  [CommRing E'] [Algebra F' E'] (j : F ≃+* F') (k : E ≃+* E')
  (hjk : ∀ a : F, k (algebraMap F E a) = algebraMap F' E' (j a)) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution (b : (mapPl j v).adicCompletion F') (e : E') :
    tensFrom j k hjk v (b ⊗ₜ e) = (compEquiv j v).symm b ⊗ₜ k.symm e := by
  letI : Algebra F' (v.adicCompletion F ⊗[F] E) :=
    ((algebraMap F (v.adicCompletion F ⊗[F] E)).comp j.symm.toRingHom).toAlgebra
  unfold tensFrom
  erw [Algebra.TensorProduct.productMap_apply_tmul]
  show ((compEquiv j v).symm b ⊗ₜ[F] (1 : E)) * ((1 : v.adicCompletion F) ⊗ₜ[F] k.symm e) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end Formalism.L2.SG.Pf.AlTie
