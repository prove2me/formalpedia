-- Prove2me | solution 1 for MainStatements.WeightKernel.Dec.DDecay.tsum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:46:34.987666+00:00
-- url     : https://prove2.me/submissions/fce86852-3839-4c51-ad8f-7a447b410852

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_ef.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_DDecay
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_AdelicU_ratEmb_injective
import Theorems.hex_36.hex_f5.Thm_GlobalTheory_CompanionTheory_RegInt_isIsoFrame_firstCols
import Theorems.hex_f7.hex_c1.Thm_GlobalTheory_Cusp_map_unipRat
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.TruncKer GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.Dec
open MainStatements.WeightKernel.Dec.DDecay
namespace MainStatements.WeightKernel.Dec.DDecay
theorem _root_.solution (D : D7) (V : HSp D) (r : ℕ) (X Y : Matrix (Fin V.rank) (Fin r) D.host.E)
    (hW : IsWittFrame D.sp.cm.sig V.gram X Y) (j : Fin r)
    (hB : NA (frameFlag (isIsoFrame_firstCols hW j)) = unipRad D.sp.cm.sig V.gram (pre X j))
    (g : GA D V → ℂ) :
    ∑' ν : (frameFlag (isIsoFrame_firstCols hW j)).unipRat D.sp.cm, g (rat V ν) =
      ∑' ν : NF D.sp.cm.sig V.gram (pre X j), g ν := by
  have hS : ((NF D.sp.cm.sig V.gram (pre X j) : Subgroup (GA D V)) : Set (GA D V)) =
      rat V '' (((frameFlag (isIsoFrame_firstCols hW j)).unipRat D.sp.cm : Subgroup (GF V)) : Set (GF V)) := by
    rw [← Subgroup.coe_map, map_unipRat, hB]; rfl
  calc ∑' ν : (frameFlag (isIsoFrame_firstCols hW j)).unipRat D.sp.cm, g (rat V ν)
      = ∑' b : (rat V '' (((frameFlag (isIsoFrame_firstCols hW j)).unipRat D.sp.cm : Subgroup (GF V)) :
          Set (GF V))), g b := (tsum_image g (ratEmb_injective _ _).injOn).symm
    _ = ∑' c : ((NF D.sp.cm.sig V.gram (pre X j) : Subgroup (GA D V)) : Set (GA D V)),
          g (Equiv.setCongr hS c) := (Equiv.tsum_eq (Equiv.setCongr hS) (fun b => g b)).symm
    _ = ∑' ν : NF D.sp.cm.sig V.gram (pre X j), g ν := rfl
end MainStatements.WeightKernel.Dec.DDecay
