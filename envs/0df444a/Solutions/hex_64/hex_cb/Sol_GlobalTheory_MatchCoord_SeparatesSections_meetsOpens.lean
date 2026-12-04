-- Prove2me | solution 1 for GlobalTheory.MatchCoord.SeparatesSections.meetsOpens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:43.603156+00:00
-- url     : https://prove2.me/submissions/a5120b79-87f6-4324-a653-ee05dae3b08b

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_c1.hex_22.Thm_GlobalTheory_MatchCoord_valF_sec_ne_zero_iff
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_nonzeroLocus_chartSec_id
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}
namespace GlobalTheory.MatchCoord
namespace SeparatesSections
theorem _root_.solution (hL : IsAmpleLB L) (h : SeparatesSections L x) : MeetsOpens x := by
  intro U y hy
  by_contra hne
  obtain ⟨n, hn, s, hs, hle, -⟩ := hL.exists_affine_le hy
  let a : ChartPull (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => (n : ℤ))) (lbPow L n) (𝟙 X) :=
    { idx := fun j _ => j 0
      le := fun j y hy => mem_powChart.2 (Set.mem_iInter.1 hy 0)
      g := fun y j j' hj hj' => by
        refine (gm_linComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => (n : ℤ)) (𝟙 _) y j j' hj hj').trans
          (Eq.trans ?_ (gm_lbPow_g n (𝟙 X) y _ _ (mem_powChart.2 (Set.mem_iInter.1 hj 0))
            (mem_powChart.2 (Set.mem_iInter.1 hj' 0))).symm)
        rw [Fin.prod_univ_one, Category.id_comp, zpow_natCast] }
  have e : nonzeroLocus (chartSec a s) = nonzeroLocus s := nonzeroLocus_chartSec_id a s fun _ J hJ =>
    ⟨fun _ => J PUnit.unit, Set.mem_iInter.2 fun _ => mem_powChart.1 hJ⟩
  have h0 := h n hn (chartSec a s) fun j b hb => by
    by_contra h₁
    exact hne ⟨j, le_of_mem (hle (e.le (mem_of_le ((valF_sec_ne_zero_iff (chartSec a s) (k := b) hb).1 h₁))))⟩
  obtain ⟨b, hb⟩ := Opens.mem_iSup.1 (e.ge hs)
  rw [h0 b] at hb
  exact (Scheme.basicOpen_zero _ _).le hb
end SeparatesSections
end GlobalTheory.MatchCoord
