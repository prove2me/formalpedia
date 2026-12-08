-- Prove2me | solution 1 for GlobalTheory.FrComb.latVac_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:52:07.376478+00:00
-- url     : https://prove2.me/submissions/57707e5b-2d9a-4c6d-a8d9-3c08619c9694

import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Theorems.hex_20.hex_11.Thm_GlobalTheory_FrComb_actO_real
import Theorems.hex_73.hex_50.Thm_GlobalTheory_FrComb_nsmul_fin
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrComb
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.FrComb
theorem _root_.solution {S T : HSp D} {χS χT : (AE D)ˣ →* Circle} {om : Om S T} (hom : IsWeilDatumO ψ S T χS χT om)
    {g : GA D S} {h : GA D T} (hg : g ∈ GinfC S) (hh : h ∈ GinfC T) {LS : Set (Fin S.rank → D.host.E)}
    {LT : Set (Fin T.rank → D.host.E)} {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hl : IsLatVac (heisO ψ S T) (latO S T LS LT fun _ => True) f) :
    IsLatVac (heisO ψ S T) (latO S T LS LT fun _ => True) (om (g, h) f) := by
  refine ⟨fun u hu => ?_, fun e he u hu hu' => ?_⟩
  · calc heisO ψ S T (2 • u) (om (g, h) f) = heisO ψ S T (actO S T g h (2 • u)) (om (g, h) f) := by
          rw [actO_real hg hh (nsmul_fin (GlobalTheory.SplitScalar.latO_fin hu) 2)]
      _ = om (g, h) (heisO ψ S T (2 • u) f) := (hom.om_heis g h _ f hf).symm
      _ = om (g, h) f := by rw [hl.1 u hu]
  · calc heisO ψ S T u (om (g, h) f) = heisO ψ S T (actO S T g h u) (om (g, h) f) := by
          rw [actO_real hg hh (GlobalTheory.SplitScalar.latO_fin hu)]
      _ = om (g, h) (heisO ψ S T u f) := (hom.om_heis g h _ f hf).symm
      _ = om (g, h) f := by rw [hl.2 e he u hu hu']
end GlobalTheory.FrComb
