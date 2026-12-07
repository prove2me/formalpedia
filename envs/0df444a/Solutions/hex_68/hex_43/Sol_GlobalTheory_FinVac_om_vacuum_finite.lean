-- Prove2me | solution 1 for GlobalTheory.FinVac.om_vacuum_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:51:56.426788+00:00
-- url     : https://prove2.me/submissions/a70d5b1e-403e-4faa-ac67-ff89ae47099f

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoFinitePlaceTruncationAdeleE
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_74.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplitting
import Theorems.hex_6c.hex_99.Thm_GlobalTheory_FinVac_eig_limit
import Theorems.hex_71.hex_ec.Thm_GlobalTheory_FinVac_eig_mul
import Theorems.hex_00.hex_e5.Thm_GlobalTheory_FinVac_eig_one
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_FinVac_exists_placeIdem
import Theorems.hex_34.hex_50.Thm_GlobalTheory_FinVac_exists_detAt
import Theorems.hex_2e.hex_e1.Thm_GlobalTheory_FinVac_stab_of_isMov
import Theorems.hex_05.hex_2f.Thm_GlobalTheory_FinVac_cut_empty
import Theorems.hex_16.hex_b6.Thm_GlobalTheory_FinVac_cut_cons
import Theorems.hex_a2.hex_0d.Thm_GlobalTheory_FinVac_tendsto_cut
import Theorems.hex_8a.hex_3c.Thm_GlobalTheory_FinVac_exists_trunc
import Theorems.hex_0f.hex_95.Thm_GlobalTheory_FinVac_unram_cut
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_a2.Thm_Formalism_L2_DIV_frame_exists_alt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d4.hex_9f.Thm_GlobalTheory_BesselGap_cut_empty
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_22.hex_0d.Thm_GlobalTheory_HeckeProduct_tendsto_cut
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_90.hex_ad.Thm_GlobalTheory_T_weilOperator_lattice_stabiliser_fixes_vacuum_nonsplit
import Theorems.hex_7b.hex_36.Thm_GlobalTheory_VecInv_mem_latO_iff
import Theorems.hex_65.hex_96.Thm_GlobalTheory_VecInv_om_latVac_split
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory.VecInv GlobalTheory.GeoActCompare.TameConj
open GlobalTheory GlobalTheory.FinVac
variable {D : D7}
namespace GlobalTheory.FinVac
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsInfFam θ → S.SigOK → T.SigOK → ∀ (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → (∃ η, IsEtaTilde D η) → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS ∧ UnramAt ε χT) → ∀ (sS : Fam S) (sT : Fam T), (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ (ΛS : Lt D.host.E S.rank) (ΛT : Lt D.host.E T.rank), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ f, IsVacO ψ θ S T sS sT (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) f → ∀ k ∈ GfC S, ∀ k' ∈ GfC T, GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt S k) ΛS ΛS → GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T k') ΛT ΛT → ∀ x y : (AE D)ˣ, FinUnit x → FinUnit y → IsDetRoot S k x → IsDetRoot T k' y → om (k, k') f = ((((χT x)⁻¹ * χS y : Circle)) : ℂ) • f := by
  intro D S T ψ θ _ _ _ χS χT om hW hη hun sS sT _ _ ΛS ΛT hS hT f hf k hk k' hk' mk mk' x y hx hy rx ry
  obtain ⟨βS, hβS⟩ := Formalism.L2.DIV.frame_exists_alt D.host.F D.host.E _ ΛS hS.1
  obtain ⟨βT, hβT⟩ := Formalism.L2.DIV.frame_exists_alt D.host.F D.host.E _ ΛT hT.1
  have hg := stab_of_isMov S hβS hk mk
  have hh := stab_of_isMov T hβT hk' mk'
  have hth := hf.2.theta
  have hvac := hf.2.lat
  choose ε hε using exists_placeIdem (D := D)
  obtain ⟨κ, a0, a1, a2, a3⟩ := exists_trunc hε S βS
  obtain ⟨μ, b0, b1, b2, b3⟩ := exists_trunc hε T βT
  have hloc : ∀ v, om (κ {v} k, μ {v} k') f = ((((χT (cut _ (idS_idem hε {v}) x))⁻¹ *
      χS (cut _ (idS_idem hε {v}) y) : Circle)) : ℂ) • f := by
    intro v
    obtain ⟨p1, p2, p3⟩ := a2 v k hg
    obtain ⟨q1, q2, q3⟩ := b2 v k' hh
    have hlat := mem_latO_iff hβS hβT p1.2 q1.2
    have hv : idS ε {v} = algebraMap (AF D.host.F) (AE D) (ε v) := by rw [idS, Finset.sum_singleton]
    by_cases hsp : ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) (ε v)
    · obtain ⟨e, he, hb⟩ := hsp
      obtain ⟨u, hu, eu⟩ := exists_detAt S hη hW.resT he (idS_idem hε {v}) (hb.trans hv.symm) hx rx p3
      obtain ⟨w, hw, ew⟩ := exists_detAt T hη hW.resS he (idS_idem hε {v}) (hb.trans hv.symm) hy ry q3
      rw [← eu, ← ew]
      exact om_latVac_split D ψ S T ΛS ΛT χS χT om hW hS hT e he _ _
        (fun i j => by rw [hb]; exact p2 i j) (fun i j => by rw [hb]; exact q2 i j) hlat u w hu hw f hth hvac
    · obtain ⟨uS, uT⟩ := hun v _ ⟨hε v, hsp⟩
      rw [unram_cut uT _ hv hx, unram_cut uS _ hv hy, inv_one, mul_one, Circle.coe_one, one_smul]
      exact GlobalTheory.T.weilOperator_lattice_stabiliser_fixes_vacuum_nonsplit D ψ S T ΛS ΛT χS χT om hW hS hT hη v _ ⟨hε v, hsp⟩ uS uT _ _ p2 q2 hlat f hth hvac
  have hfin : ∀ s, om (κ s k, μ s k') f = ((((χT (cut _ (idS_idem hε s) x))⁻¹ *
      χS (cut _ (idS_idem hε s) y) : Circle)) : ℂ) • f := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact eig_one om χT χS f (a0 k) (b0 k') (cut_empty hε x) (cut_empty hε y)
    | cons v s hv ih =>
      exact eig_mul om χT χS (hloc v) ih (a1 v s hv k) (b1 v s hv k') (cut_cons hε hv x) (cut_cons hε hv y)
  exact eig_limit om χT χS (hW.om_cont f hth) hW.hecT.1 hW.hecS.1 (a3 k hg) (b3 k' hh) (tendsto_cut hε hx)
    (tendsto_cut hε hy) hfin
end GlobalTheory.FinVac
