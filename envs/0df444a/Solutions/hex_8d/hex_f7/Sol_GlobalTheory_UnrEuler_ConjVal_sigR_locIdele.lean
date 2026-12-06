-- Prove2me | solution 1 for GlobalTheory.UnrEuler.ConjVal.sigR_locIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:02.367932+00:00
-- url     : https://prove2.me/submissions/9bff92d8-48f5-4824-8b6a-4d06e4668f53

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverse
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9a.hex_fc.Thm_GlobalTheory_LFun_SplitVal_sigR_extZero
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_LFun_coe_locIdele
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_LFun_finSingle_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrEuler.ConjVal
theorem _root_.solution {σ : E →ₐ[F] E} {c : E ≃+* E} (hc : ∀ x, σ x = c x) (w : HeightOneSpectrum (𝓞 E))
    (x : ((conjSrc c w).adicCompletion E)ˣ) :
    sigR (AF F) σ (locIdele F (conjSrc c w) x : AF F ⊗[F] E) =
      locIdele F w (Units.map (conjLoc c w).toMonoidHom x) := by
  classical
  rw [coe_locIdele, coe_locIdele, RingHom.map_add, RingHom.map_sub, RingHom.map_one, SplitVal.sigR_extZero,
    SplitVal.sigR_extZero, RingHom.map_one]
  congr 2
  rw [RingEquiv.eq_symm_apply, GlobalTheory.DefU.ClassFin.finAdEquiv_sigR σ c hc, RingEquiv.apply_symm_apply]
  refine FiniteAdeleRing.ext _ fun u => ?_
  change conjLoc c u (Neutral.B1.finiteSingle E (conjSrc c w) x (conjSrc c u)) = _
  by_cases e : u = w
  · subst e
    rw [finSingle_self, finSingle_self]
    rfl
  · rw [finSingle_ne e, finSingle_ne ((conjSrc_injective c).ne e), map_one]
end GlobalTheory.UnrEuler.ConjVal
