-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.ProdGalois.transl_lift_fst_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:44:28.471973+00:00
-- url     : https://prove2.me/submissions/253bd29b-2db9-4f0c-a1c1-0a78573708bc

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
import Theorems.hex_c8.hex_6f.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_transl_lift_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.ProdGalois
variable {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.Hecke.ProdGalois
theorem _root_.solution {A : Over S} [GrpObj A] [IsCommMonObj A] (h₁ h₂ : 𝟙_ (Over S) ⟶ A) :
    (transl (lift h₁ h₂ : 𝟙_ (Over S) ⟶ G2 A)).left ≫ (fst A A).left = (fst A A).left ≫ (transl h₁).left := by
  rw [← Over.comp_left, transl_lift_fst, Over.comp_left]
end GlobalTheory.UPel.HT.Hecke.ProdGalois
