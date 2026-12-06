-- Prove2me | solution 2 for GlobalTheory.SphTrans.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:07.907608+00:00
-- url     : https://prove2.me/submissions/e58bd6a3-d2fa-405e-80fe-d8c098efe373

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentPreservesLatticeHat
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Theorems.hex_2e.hex_1a.Thm_GlobalTheory_SphTrans_stab_iff_conj
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_SphTrans_cosetRep_transfer
import Theorems.hex_02.hex_b0.Thm_GlobalTheory_SphTrans_div_conj
import Theorems.hex_62.hex_2e.Thm_GlobalTheory_SphTrans_mul_of_isPrimeIdem
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_SphTrans_suppF_iff
import Theorems.hex_03.hex_3b.Thm_Formalism_DivisionValues_StepBAux_supp_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_HeckeTrans_conj_inv
import Theorems.hex_18.hex_06.Thm_GlobalTheory_HeckeTrans_lat_inv
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_HeckeTrans_supp_conj
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.SphTrans
theorem _root_.solution {V V' : HSp D} (hr : V'.rank = V.rank) {P : Pl D.host.E}
    (J : Matrix (Fin V'.rank) (Fin V.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))
    (J' : Matrix (Fin V.rank) (Fin V'.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))
    (h1 : HMul.hMul J J' = 1) (h2 : HMul.hMul J' J = 1) (Φ : GfC V ≃* GfC V')
    (hc : ∀ g : GfC V, HMul.hMul (finMat D.sp.cm.sig V'.gram (Φ g : GA D V')) J =
      HMul.hMul J (finMat D.sp.cm.sig V.gram (g : GA D V)))
    (hL : ∀ e f, IsPrimeIdem P e f →
      ∀ y, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V ↔ finPart D f • J.mulVec y ∈ Formalism.L2.NTheta.LamHat V')
    (loc : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V)
    (loc' : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V', finPart D f • y ∈ Formalism.L2.NTheta.LamHat V')
    {R : Finset (GA D V)} {R' : Finset (GA D V')} (hR' : ∀ k ∈ R', k ∈ GfC V')
    (hRR : ∀ k : GfC V, (k : GA D V) ∈ R ↔ (Φ k : GA D V') ∈ R') {d : List ℤ} (h : GlobalTheory.Hk3.SphOp V P d R) :
    GlobalTheory.Hk3.SphOp V' P d R' := by
  obtain ⟨e, f, ϖ, α, hO, hP, p1, p2, hd, -, -, hα, ⟨hlen, hdiv⟩, hR, hC⟩ := h
  obtain ⟨-, -, T3, -⟩ := GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V
  obtain ⟨hff, -, hG, -⟩ := T3 P e f hP
  have hef : finPart D e * finPart D f = finPart D e := by rw [← RingHom.map_mul, mul_of_isPrimeIdem hP hff]
  have hc' := fun g => conj_inv h1 h2 (hc g)
  have hS : ∀ g : GfC V, SuppF V f g ↔ SuppF V' f (Φ g) := fun g => by
    rw [suppF_iff f g.2, suppF_iff f (Φ g).2]
    exact ⟨supp_conj h1 (hc g), supp_conj h2 (hc' g)⟩
  refine ⟨e, f, ϖ, Φ ⟨α, hG α hα⟩, hO, hP, p1, p2, hd, fun _ _ => Iff.rfl, fun _ _ _ => rfl, (hS ⟨α, _⟩).1 hα,
    ⟨hlen.trans hr.symm, ?_⟩, fun γ' hγ' => ?_, ?_⟩
  · exact div_conj hr (intAE D) (fun i => finPart D (incA D ((ϖ : D.host.E) ^ (d.getD i 0)))) hef h1
      (hc ⟨α, hG α hα⟩) (hL e f hP) (loc e f hP) (loc' e f hP) hdiv
  · obtain ⟨g, e₃⟩ := Φ.surjective ⟨γ', hR' _ hγ'⟩
    obtain rfl : γ' = (Φ g : GA D V') := by rw [e₃]
    exact (hS g).1 (hR _ ((hRR g).2 hγ'))
  · refine cosetRep_transfer Φ (fun k hk => hk.1.1) (fun k hk => hk.1.1) (fun k => ?_) hR' hRR ⟨α, hG α hα⟩ hC
    constructor
    · rintro ⟨⟨-, a, -⟩, b⟩
      have b' := (hS k).1 b
      exact ⟨⟨(Φ k).2, stab_iff_conj h1 h2 (hc k) (hL e f hP) (loc' e f hP) ((suppF_iff f (Φ k).2).1 b') a,
        fun v hv => absurd hv (Finset.notMem_empty v)⟩, b'⟩
    · rintro ⟨⟨-, a, -⟩, b⟩
      have b' := (hS k).2 b
      exact ⟨⟨k.2, stab_iff_conj h2 h1 (hc' k) (lat_inv h1 (hL e f hP)) (loc e f hP) ((suppF_iff f k.2).1 b') a,
        fun v hv => absurd hv (Finset.notMem_empty v)⟩, b'⟩
end GlobalTheory.SphTrans
