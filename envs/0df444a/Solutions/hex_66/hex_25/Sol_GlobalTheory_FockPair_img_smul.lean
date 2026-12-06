-- Prove2me | solution 1 for GlobalTheory.FockPair.img_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:33:08.818477+00:00
-- url     : https://prove2.me/submissions/d805f889-d8b1-4327-8e5a-af74abf7fb7c

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_f7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumIsFockVacuum
import Theorems.hex_f8.hex_cb.Thm_GlobalTheory_FockPair_uniq
import Theorems.hex_c4.hex_89.Thm_GlobalTheory_FockPair_at_liftN
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_FockPair_vals_liftN
import Theorems.hex_b2.hex_40.Thm_GlobalTheory_FockPair_at_smul
import Theorems.hex_94.hex_e4.Thm_GlobalTheory_FockPair_vals_smul
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_FockPair_cx_smul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_FockPair_pt_smul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FockPair
open GlobalTheory.ThK.EvAt0.PolD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d} [IsTotallyReal F]
namespace GlobalTheory.FockPair
theorem _root_.solution (hcm : IsCMExt F E σ) (M : Model σ X W) (τ : ∀ w : InfinitePlace F, EmbOver E w) {ξ : E}
    (hξ : ∀ w, ((τ w).1 ξ).im ≠ 0) (ε : InfinitePlace F → ℤˣ) (t : ℝ) (x) :
    liftN τ ξ (cx X W ε (vals τ (pt M (t • x)))) = realAd F t • liftN τ ξ (cx X W ε (vals τ (pt M x))) := by
  apply uniq hcm τ (at_liftN τ ξ _) (at_smul (at_liftN τ ξ _) _)
  rw [vals_smul, vals_liftN τ hξ, vals_liftN τ hξ, pt_smul, vals_smul, cx_smul]
end GlobalTheory.FockPair
