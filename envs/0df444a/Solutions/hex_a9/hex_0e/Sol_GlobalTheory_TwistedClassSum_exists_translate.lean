-- Prove2me | solution 1 for GlobalTheory.TwistedClassSum.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:17.287578+00:00
-- url     : https://prove2.me/submissions/4cbcffe7-c6f0-4ebc-97ee-5db5a8d8096d

import Mathlib
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCoreStatement
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedDataStatement
import Definitions.hex_32.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuplesStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientFieldStatement
import Definitions.hex_ba.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRationalOfOneMapOverL
import Theorems.hex_43.hex_03.Thm_GlobalTheory_TwistedClassSum_rdAd_of_isBC
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_TwistedClassSum_weight_eq
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_45.hex_de.Thm_GlobalTheory_KeyNormalForm_weight_eq
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistedClassSum
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.OneMapTuples GlobalTheory.OnTies GlobalTheory.TwistField GlobalTheory.RealIndexBound GlobalTheory.AdTh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {i : Fin D.R.m}
variable {Tp : Type} {tup : Tp → T0} (O : OMDat T.toCore R i Tp tup)
variable {O}
namespace GlobalTheory.TwistedClassSum
theorem _root_.solution (fw : FWTie T R κ v₀) {ph : ℂ}
    (hP : O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0))
    (hrow : O.OneMapOf (κ i) (v₀ i (sg0 D A)) (T.cE ((i : ℕ) + 1) O.s0) ph) :
    ∃ z k, Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG z) k ∧ ∀ t, ∃ ze : D.what₂.LL, ∀ x, O.Plc t x →
      ∃ f ∈ cuspOf O (κ i), IsCls O t x f ∧ ∀ q, ph * O.thAd t x q = D.what₂.embLL ze *
        ((lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * (chiG R i z * rdAd O f (q.out * k))) := by
  obtain ⟨hE, ⟨-, hC, hA, -, -, z, -, h1⟩, -⟩ := hrow
  obtain ⟨k, hk, -⟩ := hP.lift.lev z
  have hV : T.V ((i : ℕ) + 1) T.σ₀ = Wc D i := O.hV
  refine ⟨z, k, hk, fun t => ?_⟩
  obtain ⟨s, ⟨ze, rfl⟩, -, h1⟩ := h1 t
  refine ⟨ze, fun x hx => ?_⟩
  obtain ⟨⟨f, hf, hf'⟩, h2⟩ := h1 x hx
  have hs := ((mem_cusp _ _ _ _ _ _).1 hf).1
  refine ⟨f, hf, hf', fun q => ?_⟩
  obtain ⟨m, as, fs, hfs, hBC⟩ := hC _ _ f hf
  have h3 := rdAd_of_isBC hV (hA _ _ z m as fs f hs (fun l => ((mem_cusp _ _ _ _ _ _).1 (hfs l)).1) hBC) q.out
  have h4 : ∀ l, psi T _ hV (actLev T.Q.c O.lev2 z (fs l)) q.out = chiG R i z * psi T _ hV (fs l) (q.out * k) := fun l =>
    (hE z k hk (fs l) (by rw [weight_eq fw]; exact hfs l)).2 q.out
  have h5 : ph * O.thAd t x q = D.what₂.embLL ze * T.cE ((i : ℕ) + 1) O.s0 (O.dict q.out).1 *
      (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * (O.mu q.out * rdU (unfBC O.hle (T.U ((i : ℕ) + 1)) (inC O.c'))
        (actLev O.c' O.lev2 z f) (O.dict q.out).1 (O.dict q.out).2) := h2 f hs hf' q
  have h6 : rdAd O (actLev O.c' O.lev2 z f) q.out = chiG R i z * rdAd O f (q.out * k) := by
    rw [h3, rdAd_of_isBC hV hBC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h4]; ring
  rw [← h6, h5, rdAd]
  ring
end GlobalTheory.TwistedClassSum
