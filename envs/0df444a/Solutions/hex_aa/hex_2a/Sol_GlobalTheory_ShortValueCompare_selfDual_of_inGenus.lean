-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.selfDual_of_inGenus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:01.47368+00:00
-- url     : https://prove2.me/submissions/4d42cbb7-9969-44b4-a795-3eaadaae2d52

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_NormFactorThetaValue
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Theorems.hex_e6.hex_e7.Thm_GlobalTheory_ShortValueCompare_mem_of_forall_prime
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_ShortValueCompare_stdForm_nsmul
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GenusLatCompare_exists_uniform
import Theorems.hex_14.hex_e1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleHarmonicLattice_std_selfDual
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortValueCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.GenusLatCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ShortValueCompare
theorem _root_.solution {n : ℕ} {Λ : Lat E n} (h : Λ.InGenus) : Λ.SelfDual := by
  classical
  refine fun x => ⟨fun hx y hy => ?_, fun hx => mem_of_forall_prime _ _ fun p hp => ?_⟩
  · have := mem_of_forall_prime (stdMod E 1) (fun _ => stdForm x y) fun p hp => by
      obtain ⟨g, hg, h1, -⟩ := h p hp
      obtain ⟨a, ha, x', hx', ex⟩ := h1 x hx
      obtain ⟨b, hb, y', hy', ey⟩ := h1 y hy
      obtain ⟨o, ho⟩ := (std_selfDual x').1 hx' y' hy'
      refine ⟨a * b, fun hd => (hp.dvd_mul.1 hd).elim ha hb, mem_stdMod.2 fun _ => ⟨o, ?_⟩⟩
      rw [ho, ← hg]
      exact (congrArg₂ stdForm ex ey).trans (stdForm_nsmul a b x y)
    exact mem_stdMod.1 this 0
  · obtain ⟨g, hg, -, h2⟩ := h p hp
    obtain ⟨k, hk, hu⟩ := exists_uniform hp ((Lat.std E n).map g).fg h2
    refine ⟨k * k, fun hd => (hp.dvd_mul.1 hd).elim hk hk, ?_⟩
    rw [mul_smul]
    refine hu _ ⟨g.symm (k • x), (std_selfDual _).2 fun y hy => ?_, g.apply_symm_apply _⟩
    obtain ⟨o, ho⟩ := hx _ (hu _ ⟨y, hy, rfl⟩)
    refine ⟨o, ?_⟩
    rw [ho, ← hg (g.symm _), g.apply_symm_apply]
    have e1 := stdForm_nsmul 1 k x (g y)
    have e2 := stdForm_nsmul k 1 x (g y)
    rw [one_smul] at e1 e2
    rw [e2, mul_comm, ← e1]
    rfl
end GlobalTheory.ShortValueCompare
