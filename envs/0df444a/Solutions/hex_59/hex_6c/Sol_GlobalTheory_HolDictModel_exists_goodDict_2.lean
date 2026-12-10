-- Prove2me | solution 2 for GlobalTheory.HolDictModel.exists_goodDict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T05:49:12.188904+00:00
-- url     : https://prove2.me/submissions/ac7fa86b-cd5b-4842-ab09-5aab546db582

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolomorphicSectionSignatureOneOne
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_HolDictModel_goodDict_of_ctx
import Theorems.hex_7c.hex_5a.Thm_GlobalTheory_HolDictModel_exists_holModel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_Member_Inhab_exists_ctx_ok_at_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDictModel
open GlobalTheory.HolDict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.HolDictModel
theorem _root_.solution (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) (lam : Fin (D.sp.W j).rank → ℝ) (hl : Formalism.QuantumDeterminants.IsHCParam lam)
    (hσ : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (σ : Mt (D.sp.W j).rank → (H →L[ℂ] H)),
      IsDS (fun a => decide ((a : ℕ) < (D.R.sigW j).1)) lam σ) (w : D.what₂.Tau → Fin (D.sp.W j).rank → ℤ) :
    ∃ (S : D.what₂.Tau → SPar) (M : DSModel (D.sp.W j) S) (θ : InfFam D) (n : ℕ) (X : Fin n → Data D.host.E (D.sp.W j).rank)
      (la : ∀ k, Wt (X k).Ψ _) (dict : _) (Kf : Subgroup (GA D (D.sp.W j))), HolShape M ∧ (∀ ρ, M.lam ρ = lam) ∧ 0 < n ∧
        3 ≤ (D.sp.W j).rank ∧ IsLevelK (D.sp.W j) (D.host.g 0 * D.host.g 1) Kf ∧
        GoodDict θ M w rfl X la dict (fun _ => 1) (fun _ => 1) Kf := by
  obtain ⟨S, M, hM, hlam, hq⟩ := exists_holModel j hj lam hl hσ
  obtain ⟨l, Xo, c, σ, C, hC, h3, hn, hl⟩ := GlobalTheory.Member.Inhab.exists_ctx_ok_at_lift D j hj
  obtain ⟨θ, dict, Kf, hK, hG⟩ := goodDict_of_ctx C hC M hM hq w
  exact ⟨S, M, θ, _, _, _, dict, Kf, hM, hlam, hn, h3, hl ▸ hK, hG⟩
end GlobalTheory.HolDictModel
