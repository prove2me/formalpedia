-- Prove2me | solution 1 for GlobalTheory.SignProj.exists_proj_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:31.666758+00:00
-- url     : https://prove2.me/submissions/4f7bb3e6-cbff-4a57-b6bc-968560844937

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
import Theorems.hex_1e.hex_5c.Thm_GlobalTheory_SignProj_isIsotropic_sub
import Theorems.hex_e2.hex_67.Thm_GlobalTheory_SignProj_eps_mul_self
import Theorems.hex_fb.hex_ac.Thm_GlobalTheory_SignProj_rank_eps_pos
import Theorems.hex_ec.hex_e7.Thm_GlobalTheory_SignProj_rank_eps_lt
import Theorems.hex_15.hex_36.Thm_GlobalTheory_SignProj_comm_of_mem_levi
import Theorems.hex_a3.hex_a0.Thm_GlobalTheory_SignProj_mem_unipRad
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_cb.hex_75.Thm_GlobalTheory_Cusp_IsoFlag_emb_mem_unip
import Theorems.hex_12.hex_e4.Thm_GlobalTheory_Cusp_IsoFlag_unip_single
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act parab unipRad)
open GlobalTheory.SplitFlag
open scoped Matrix TensorProduct
namespace GlobalTheory.SignProj
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (u : SV (wittIndex V)), u ≠ 0 →
    ∃ (ε : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (hW : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.IsIsotropic V (Φ.sub u)), ε * ε = ε ∧
      0 < ε.rank ∧ ε.rank < V.rank ∧
      (∀ γ : GF V, rat V γ ∈ Φ.levi D.sp.cm (AF D.host.F) {u} → γ.1.1 * ε = ε * γ.1.1) ∧
      ∀ v (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (g : GLoc D.sp.cm.sig V.gram v),
        ε.map τ * ((splitHom D.sp.cm.sig V.gram τ g).1 - 1) * (1 - ε.map τ) = (splitHom D.sp.cm.sig V.gram τ g).1 - 1 →
        emb D.sp.cm.sig V.gram v g ∈ NA (IsoFlag.single hW) := by
  intro D V Φ u hu
  refine ⟨GlobalTheory.SignProj.eps Φ u, GlobalTheory.SignProj.isIsotropic_sub Φ u hu, GlobalTheory.SignProj.eps_mul_self Φ u,
    GlobalTheory.SignProj.rank_eps_pos Φ u hu, GlobalTheory.SignProj.rank_eps_lt Φ u hu,
    fun γ hγ => GlobalTheory.SignProj.comm_of_mem_levi Φ u γ hγ, fun v τ g H => ?_⟩
  refine IsoFlag.emb_mem_unip.2 ?_
  rw [IsoFlag.unip_single]
  exact GlobalTheory.SignProj.mem_unipRad Φ u hu v τ g H
end GlobalTheory.SignProj
