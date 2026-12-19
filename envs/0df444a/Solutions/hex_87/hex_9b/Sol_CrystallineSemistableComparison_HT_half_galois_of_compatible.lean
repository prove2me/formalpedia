-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.half_galois_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:49:57.629765+00:00
-- url     : https://prove2.me/submissions/be72535e-9154-441f-bf80-b1bc2d5a1926

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_c1.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HalfGaloisOfCompatible
import Theorems.hex_16.hex_78.Thm_CrystallineSemistableComparison_HT_cY
import Theorems.hex_82.hex_f3.Thm_CrystallineSemistableComparison_HT_toY_pull
import Theorems.hex_53.hex_7e.Thm_CrystallineSemistableComparison_HT_galY_pt
import Theorems.hex_78.hex_d8.Thm_CrystallineSemistableComparison_HT_toY_gal
import Theorems.hex_3a.hex_5e.Thm_CrystallineSemistableComparison_HT_H2_ACo_cup
import Theorems.hex_88.hex_e5.Thm_CrystallineSemistableComparison_HT_H2_Hyp_add
import Theorems.hex_8e.hex_ad.Thm_CrystallineSemistableComparison_HT_H2_Hyp_cup
import Theorems.hex_7b.hex_72.Thm_CrystallineSemistableComparison_HT_H2_Hyp_gal
import Theorems.hex_48.hex_94.Thm_CrystallineSemistableComparison_HT_H2_Hyp_lin
import Theorems.hex_ad.hex_6e.Thm_CrystallineSemistableComparison_HT_H2_Hyp_nat
import Theorems.hex_e2.hex_ae.Thm_CrystallineSemistableComparison_HT_H2_Hyp_one
import Theorems.hex_ad.hex_0b.Thm_CrystallineSemistableComparison_HT_H2_Hyp_sh
import Theorems.hex_ef.hex_fe.Thm_CrystallineSemistableComparison_HT_comp_add
import Theorems.hex_d9.hex_97.Thm_CrystallineSemistableComparison_HT_comp_cup
import Theorems.hex_7b.hex_cf.Thm_CrystallineSemistableComparison_HT_comp_gal
import Theorems.hex_ef.hex_f1.Thm_CrystallineSemistableComparison_HT_comp_one
import Theorems.hex_60.hex_49.Thm_CrystallineSemistableComparison_HT_comp_pull
import Theorems.hex_e5.hex_7f.Thm_CrystallineSemistableComparison_HT_comp_sh
import Theorems.hex_3a.hex_a0.Thm_CrystallineSemistableComparison_HT_comp_smul
import Theorems.hex_52.hex_d5.Thm_CrystallineSemistableComparison_HT_toY_isFirstChern_iff
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_cf.hex_21.Thm_P2M_CrystallineSemistableComparison_HT_H2_Hyp_c1__aeedae0ac64a
import Theorems.hex_97.hex_2f.Thm_P2M_CrystallineSemistableComparison_HT_H2_Hyp_lin__2f85c82f6d33


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg H2
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (ht : TFil l) (hs : CrisSurj l)
  {S : ∀ m, Lv (cb K ht hs) (m + 1)} (H : Hyp S)
include H
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (hg : ∀ (m : ℕ) (σ : K.fixingSubgroup), Nonempty (LHom (S m) (S m)
    (ACris.galCris (IntermediateField.fixingSubgroupEquiv K σ)) (galBase (IntermediateField.fixingSubgroupEquiv K σ))
    (period_ring_base.σC σ.1).toRingHom (qC l (period_ring_base.χ σ.1)))) :
    Half2 (K := K) ht fun x => gam S (toY ht hs x) where
  add hM _ _ x y hx hy a := H.add hM (cY ht hs hx) (cY ht hs hy) (cY ht hs (comp_add hx hy)) a
  lin hM _ _ c x hx a φ := H.lin hM c (cY ht hs hx) (cY ht hs (comp_smul c hx)) a φ
  lin' hM _ _ x hx a k φ := H.lin' hM (cY ht hs hx) a k φ
  sh hM _ _ _ k h x hx a := H.sh hM k h (cY ht hs hx) (cY ht hs (comp_sh ht k h hx)) a
  gal {M} hM r _ σ x hx a φ := H.gal hM (hg r σ).some (galY ht hs M σ) (galY_pt ht hs M σ) (cY ht hs hx) _
    (cY ht hs (comp_gal σ hx)) (fun n => galBase_cris _ n) (toY_gal ht hs σ x) a φ
  nat u hu hM hN _ _ x hx a φ := H.nat hM hN u hu (cY ht hs hx) _ (cY ht hs (comp_pull u hu hx)) (toY_pull ht hs u hu x) a φ
  cup hM _ _ _ _ _ h x y hx hy _ _ b b' c φ := H.cup hM h (cY ht hs hx) (cY ht hs hy) (cY ht hs (comp_cup h hx hy)) b b' c φ
  one {M} hM φ := H.one hM (cY ht hs (comp_one M)) φ
  c1 hM D hD x c hx h1 h2 := H.c1' hM D hD _ c (cY ht hs hx) ((toY_isFirstChern_iff ht hs D x).2 h1) h2
end CrystallineSemistableComparison.HT
