-- Prove2me | solution 1 for GlobalTheory.Mass.UnimodLoc.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:39.24665+00:00
-- url     : https://prove2.me/submissions/31dedbcb-67a1-4e1b-b538-f5d190adfdd6

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_Mass_UnimodLoc_mem_loc_iff
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.UnimodLoc
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.UnimodLoc
theorem _root_.solution (L : Submodule (𝓞 K) V) (hL : Submodule.IsLattice K L) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ x, x ∈ loc (K := K) P L ↔ ∀ i, b.repr x i ∈ semiLoc v := by
  let e := (Module.finBasis K V).equivFun
  let L₀ : Submodule (𝓞 K) (Fin (Module.finrank K V) → K) := L.map (e.toLinearMap.restrictScalars (𝓞 K))
  have hL₀ : ReciprocityTheory.MultiplicativeHeights.IsLattice L₀ := by
    refine ⟨hL.fg.map _, ?_⟩
    have : (L₀ : Set _) = e.toLinearMap '' (L : Set V) := rfl
    rw [this, Submodule.span_image, hL.span_eq_top, Submodule.map_top, LinearEquiv.range]
  obtain ⟨g, hg⟩ := exists_frame v hL₀
  refine ⟨Module.Basis.ofEquivFun (e.trans (Matrix.toLin'OfInv (Units.mul_inv g) (Units.inv_mul g))), fun x => ?_⟩
  rw [mem_loc_iff hst v hP hPv]
  refine Iff.trans ?_ (hg (e x))
  refine exists_congr fun s => and_congr_right fun _ => ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
  · exact map_smul (e.toLinearMap.restrictScalars (𝓞 K)) _ _
  · rintro ⟨y, hy, h⟩
    have := e.injective (h.trans (map_smul (e.toLinearMap.restrictScalars (𝓞 K)) _ x).symm)
    exact this ▸ hy
end GlobalTheory.Mass.UnimodLoc
