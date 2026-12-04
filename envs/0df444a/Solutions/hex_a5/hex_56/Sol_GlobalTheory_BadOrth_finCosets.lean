-- Prove2me | solution 1 for GlobalTheory.BadOrth.finCosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:58:20.925771+00:00
-- url     : https://prove2.me/submissions/a112a817-289a-42bd-acbf-498d03aa2144

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BadOrth
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace GlobalTheory.BadOrth
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ a : AE D, a * a = a → ∀ k : ℕ, 0 < k → ∃ C : Finset (WO S T), (∀ c ∈ C, IsHalf a c) ∧ ∀ s : WO S T, IsHalf a s → k • s ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) → ∃ c ∈ C, ∃ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), IsHalf a u ∧ s = c + k • u := by
  intro D S T ΛS ΛT hS hT a ha k hk
  obtain ⟨R, hR, hRm⟩ := GlobalTheory.LatFinMod.latO_finite_mod D S T ΛS ΛT hS.1.fg hT.1.fg (fun _ => True) (k * k)
    (Nat.mul_pos hk hk)
  have half' : ∀ {b : AE D} {u : WO S T}, IsHalf b u ↔ b • u = u := fun {b u} =>
    (PlaceModel.isHalf_iff S T).trans (PlaceModel.mem_half S T)
  let r : AE D := algebraMap D.host.F (AE D) ((k : D.host.F)⁻¹)
  have hrk : r * (k : AE D) = 1 := by
    rw [← map_natCast (algebraMap D.host.F (AE D)) k, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), map_one]
  have hrkz : ∀ z : WO S T, r • (k • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul (AE D) k z, smul_smul, hrk, one_smul]
  refine ⟨hR.toFinset.image (fun z => a • (r • z)), fun c hc => ?_, fun s hs hks => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    exact half'.2 (by rw [smul_smul, ha])
  · obtain ⟨z, hz, u, hu, hzu⟩ := hRm (k • s) hks
    refine ⟨a • (r • z), Finset.mem_image_of_mem _ (hR.mem_toFinset.2 hz), a • u,
      PlaceModelSum.idem_smul_latO ha hu, half'.2 (by rw [smul_smul, ha]), ?_⟩
    calc s = a • (r • (k • s)) := by rw [hrkz, half'.1 hs]
      _ = a • (r • z) + k • (a • u) := by rw [hzu, smul_add, smul_add, mul_smul, hrkz, smul_comm a k u]
end GlobalTheory.BadOrth
