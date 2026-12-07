-- Prove2me | solution 1 for GlobalTheory.CoverDatum.psi_value_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:13.60856+00:00
-- url     : https://prove2.me/submissions/70bd2653-781f-4871-92fe-7df697b92050

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Definitions.hex_17.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfRhoEqZero
import Theorems.hex_4c.hex_45.Thm_GlobalTheory_CoverDatum_rank_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_59.hex_75.Thm_GlobalTheory_CoverDatum_psi_value
import Theorems.hex_93.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardHermitianSpace_rank_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_92.hex_b0.Thm_GlobalTheory_TupleCover_iotaOK_and_frame
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
set_option maxHeartbeats 1000000
namespace GlobalTheory.CoverDatum
theorem _root_.solution {D : D7} (T : Full D) (hT : LawsFull T) (j : ℕ) (hj : InR D j) (n : ℕ) (V : HSp D)
    (hV : T.J.V j T.J.toCore.σ₀ = V) (hr : V.rank = D.R.r) (N : ℕ) (hN : 0 < N)
    (hxN : ∀ h : GA D V, T.xi (Matrix.GeneralLinearGroup.det (finHom V h)) ^ N = 1)
    (hrat : ∀ γ ∈ GQ V, T.xi (Matrix.GeneralLinearGroup.det (finHom V γ)) = 1)
    (ψ : (LaI (T.Q.Xo j) T.Q.c (T.dδ j n) ≃ₗ[𝓞 D.host.E] LaI (T.Q.Xo j) T.Q.c (T.dδ j n)) →* T.Q.c.Fˣ) (hψ : (T.dδ j n).PsiTie ψ)
    (k : LaI (T.Q.Xo j) T.Q.c (T.dδ j n) ≃ₗ[𝓞 D.host.E] LaI (T.Q.Xo j) T.Q.c (T.dδ j n))
    (s : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sim (T.Q.Dw j)) (hs : s.InGam T.Q.l (T.dδ j n).l₂)
    (hk : ∀ a, (Submodule.Quotient.mk (s.f (T.dδ j n).l₂.M a) : LaI (T.Q.Xo j) T.Q.c (T.dδ j n)) = k (Submodule.Quotient.mk a))
    (u : GA D V) (hu : Formalism.L2.Pj.gLat V u = latHat V)
    (hlift : ∀ a, ∃ w ∈ latGHat V 1, (finHom V u).1.mulVec (finVec V
      ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.J.iota j) a)) =
      finVec V ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.J.iota j) (s.f (T.dδ j n).l₂.M a)) +
        (T.dδ j n).l₂.M • w) :
    (((ψ k : T.Q.c.Fˣ) : T.Q.c.F) : ℂ) = (T.xi (Matrix.GeneralLinearGroup.det (finHom V u)) : ℂˣ) := by
  obtain ⟨hio, hx₀⟩ := GlobalTheory.TupleCover.iotaOK_and_frame T.J hT.j j hj _ T.J.toCore.good_σ₀ V hV hr
  subst hV
  obtain ⟨hr', U₂, dict₂, c0, ⟨m, hm, hc0⟩, hv⟩ := hT.xiVal j hj n
  exact psi_value _ (T.dδ j n) hr _ hio (GlobalTheory.ShortMove.rank_eq hT.j.pins hj) _ hx₀ (hT.sh.dLev j hj n) (hT.lvA j hj n) T.xi
    (m * N) (Nat.mul_pos hm hN) (fun h => by rw [mul_comm, pow_mul, hxN, one_pow]) hrat (U₂ ()) (dict₂ ()) c0
    (by rw [pow_mul, hc0, one_pow]) (hv ()) ψ hψ k s hs hk u hu hlift
end GlobalTheory.CoverDatum
