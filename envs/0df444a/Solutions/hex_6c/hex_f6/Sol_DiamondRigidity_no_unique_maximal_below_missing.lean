-- Prove2me | solution 1 for DiamondRigidity.no_unique_maximal_below_missing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:41:43.696556+00:00
-- url     : https://prove2.me/submissions/dc160c09-0568-4a26-943c-56790abd7830

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_82.hex_07.Thm_DiamondRigidity_Poset_lt_irrefl
import Theorems.hex_50.hex_c6.Thm_DiamondRigidity_Poset_lt_of_le_of_lt
import Theorems.hex_54.hex_b8.Thm_DiamondRigidity_Poset_lt_trans

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {U F : α → Prop}
    (hsat : DiamondSaturated P U F)
    {X s : α} (hXF : F X) (hXmax : ∀ y, F y → P.le y X)
    (hsU : U s) (hXs : P.lt X s) : False := by
  have hs_notF : ¬ F s := by
    intro hsF
    exact hXs.2 (P.le_antisymm X s hXs.1 (hXmax s hsF))
  rcases hsat.2.2 s hsU hs_notF with ⟨a, b, c, d, ha, hb, hc, hd, hdiam⟩
  have no_F_gt_s : ∀ y, F y → ¬ P.lt s y := by
    intro y hyF hsy
    have hys : P.lt y s := P.lt_of_le_of_lt (hXmax y hyF) hXs
    exact hsy.2 (P.le_antisymm s y hsy.1 hys.1)
  have ha_ne : a ≠ s := by
    intro has; subst has
    rcases hd with hdF | hds
    · exact no_F_gt_s d hdF (P.lt_trans hdiam.1 hdiam.2.2.1)
    · subst hds; exact P.lt_irrefl (P.lt_trans hdiam.1 hdiam.2.2.1)
  have hb_ne : b ≠ s := by
    intro hbs; subst hbs
    rcases hd with hdF | hds
    · exact no_F_gt_s d hdF hdiam.2.2.1
    · subst hds; exact P.lt_irrefl hdiam.2.2.1
  have hc_ne : c ≠ s := by
    intro hcs; subst hcs
    rcases hd with hdF | hds
    · exact no_F_gt_s d hdF hdiam.2.2.2.1
    · subst hds; exact P.lt_irrefl hdiam.2.2.2.1
  have haF : F a := ha.resolve_right ha_ne
  have hbF : F b := hb.resolve_right hb_ne
  have hcF : F c := hc.resolve_right hc_ne
  rcases hd with hdF | hds
  · exact hsat.2.1 a b c d haF hbF hcF hdF hdiam
  · subst hds
    have hb_lt_X : P.lt b X := by
      refine ⟨hXmax b hbF, ?_⟩
      intro heq; subst heq
      exact hdiam.2.2.2.2.2 (hXmax c hcF)
    have hc_lt_X : P.lt c X := by
      refine ⟨hXmax c hcF, ?_⟩
      intro heq; subst heq
      exact hdiam.2.2.2.2.1 (hXmax b hbF)
    exact hsat.2.1 a b c X haF hbF hcF hXF
      ⟨hdiam.1, hdiam.2.1, hb_lt_X, hc_lt_X, hdiam.2.2.2.2⟩
