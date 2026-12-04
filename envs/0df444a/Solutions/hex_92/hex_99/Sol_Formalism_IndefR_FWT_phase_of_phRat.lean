-- Prove2me | solution 1 for Formalism.IndefR.FWT.phase_of_phRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:38.845198+00:00
-- url     : https://prove2.me/submissions/8916e43e-41b0-4f16-9f69-2a4b6dac6c81

import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_b4.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_MuValFix
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_0f.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteReal_FWCentral
import Theorems.hex_d5.hex_95.Thm_Formalism_IndefR_FWT_FWTie_evaluates_of_lUnif
import Theorems.hex_48.hex_61.Thm_Formalism_IndefR_FWT_FWTie_rat_of_val
import Theorems.hex_32.hex_d8.Thm_Formalism_IndefR_FWT_baseEmbedding_restriction_eq_coefficientInclusion
import Theorems.hex_c9.hex_67.Thm_Formalism_IndefR_FWT_phi_eq_phiC
import Theorems.hex_7e.hex_ec.Thm_Formalism_IndefR_FWT_evAt_smul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_4b.hex_eb.Thm_Formalism_IndefR_FWT_base_embedding_good
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.JoinChr Formalism.IndefR.Links
  Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace Formalism.IndefR.FWT
theorem _root_.solution (t : FWTie T R κ v₀) (hU : R.LUnif) {i : Fin D.R.m}
    (hinj : Function.Injective (evAt R i (sg0 D A) (v₀ i (sg0 D A)))) {Tp : Type} {tup : Tp → T0}
    (O : OMDat T.toCore R i Tp tup) {ph : ℂ} (h : O.PhRat (κ i) (v₀ i (sg0 D A)) (T.cE ((i : ℕ) + 1) O.s0) ph)
    (x : A.fam.amb.FL i A.μ0) : ∃ y, (R.FW i).j (sg0 D A) y = ph • R.thG i A.μ0 (R.jV i A.μ0 x) :=
  have hV : T.V ((i : ℕ) + 1) (res T (sg0 D A)) = Wc D i := (congrArg (T.V ((i : ℕ) + 1)) (baseEmbedding_restriction_eq_coefficientInclusion t O)).trans O.hV
  have hg : ∀ y, D.what₂.embLL y = sg0 D A y := fun y => (DFunLike.congr_fun (sgAt_mk _ R.hv0) y).symm
  (h x).elim fun _ h1 => h1.elim fun a h2 => h2.elim fun f hf =>
    t.rat_of_val (t.evaluates_of_lUnif hU) (base_embedding_good T R t.alg_eq t.laws.pins.2.2.1) hV hinj a f fun g =>
      (evAt_smul i _ _ ph _ g).trans ((hf g).trans (Finset.sum_congr rfl fun _ _ =>
        congrArg₂ (· * ·) (hg _) (phi_eq_phiC O (baseEmbedding_restriction_eq_coefficientInclusion t O) hV _ _ g)))
end Formalism.IndefR.FWT
