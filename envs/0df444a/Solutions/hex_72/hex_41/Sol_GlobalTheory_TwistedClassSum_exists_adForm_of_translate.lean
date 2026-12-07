-- Prove2me | solution 1 for GlobalTheory.TwistedClassSum.exists_adForm_of_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:54.273481+00:00
-- url     : https://prove2.me/submissions/d5996421-4376-4485-8441-558f4510ea35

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
import Theorems.hex_86.hex_38.Thm_GlobalTheory_TwistedClassSum_exists_adForm
import Theorems.hex_43.hex_03.Thm_GlobalTheory_TwistedClassSum_rdAd_of_isBC
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_TwistedClassSum_weight_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_7b.hex_ca.Thm_GlobalTheory_FieldBC_secBC_and_cuspBC
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_45.hex_de.Thm_GlobalTheory_KeyNormalForm_weight_eq
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution (fw : FWTie T R κ v₀) (hHW : R.models_HW) (hU : R.LUnif)
    (hE : O.EquivAt (κ i) (T.cE ((i : ℕ) + 1) O.s0)) {z : G} {k : GA D (Wc D i)}
    (hk : Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG z) k)
    {Tp' : Type} {tup' : Tp' → T0} {O' : OMDat T.toCore R i Tp' tup'} (hF : O'.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange)
    {f : Rul (T.Q.Xo ((i : ℕ) + 1)) O'.c'} (hf : f ∈ cuspOf O' (κ i))
    {Θ : MMap (R.MW i (sg0 D A))} (hΘ : Θ ∈ R.Wall i (sg0 D A)) (c : ℂ)
    (h : ∀ q : AutQ (Wc D i), Θ (v₀ i (sg0 D A)) q.out = c *
      ((lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * (chiG R i z * rdAd O' f (q.out * k)))) :
    ∃ y, Θ = c • adForm R i y := by
  have hV : T.V ((i : ℕ) + 1) T.σ₀ = Wc D i := O.hV
  obtain ⟨m, as, fs, hfs, hBC⟩ := (GlobalTheory.FieldBC.secBC_and_cuspBC _ _ _ _ _ _ _ O'.hle).2 _ (T.U ((i : ℕ) + 1)) _ _ f hf
  have hb : ∀ l, ∃ b : D.what₂.LL, D.what₂.embLL b = (as l : ℂ) := fun l =>
    (hF ▸ (as l).2 : (as l : ℂ) ∈ D.what₂.embLL.toRatAlgHom.fieldRange)
  choose b hb using hb
  have h4 := fun l => hE z k hk (fs l) (by rw [weight_eq fw]; exact hfs l)
  refine exists_adForm fw hHW hU hV hΘ b (fun l => ⟨_, (h4 l).1⟩) c fun q => ?_
  rw [h q, rdAd_of_isBC hV hBC, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun l _ => ?_)
  have h5 : psi T _ hV (actLev T.Q.c O.lev2 z (fs l)) q.out = chiG R i z * psi T _ hV (fs l) (q.out * k) := (h4 l).2 q.out
  rw [hb]
  show _ = _ * (_ * psi T _ hV (actLev T.Q.c O.lev2 z (fs l)) q.out)
  rw [h5]
  ring
end GlobalTheory.TwistedClassSum
