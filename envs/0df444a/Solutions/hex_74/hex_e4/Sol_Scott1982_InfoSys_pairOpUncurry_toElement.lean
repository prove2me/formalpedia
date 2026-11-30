-- Prove2me | solution 1 for Scott1982.InfoSys.pairOpUncurry_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:36.909343+00:00
-- url     : https://prove2.me/submissions/c5c61ff0-0b14-4bc6-bcd6-16daefbde806

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_a5.hex_2c.Thm_Scott1982_InfoSys_ApproximableMap_comp_fstMap_pairMap
import Theorems.hex_cc.hex_fc.Thm_Scott1982_InfoSys_ApproximableMap_comp_sndMap_pairMap
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_a2.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_element_eq_of_fst_snd
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
import Theorems.hex_87.hex_44.Thm_Scott1982_InfoSys_element_toApproxMap_approxMap_toElement
import Theorems.hex_73.hex_fd.Thm_Scott1982_InfoSys_fstMap_pairElements
import Theorems.hex_00.hex_b1.Thm_Scott1982_InfoSys_sndMap_pairElements
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
namespace Scott1982.InfoSys
theorem _root_.solution (f : ApproximableMap C A) (g : ApproximableMap C B)
    (x : C.Element) :
    (pairOpUncurry A B C).toElement
      (pairElements (productSystem (functionSystem C A) (functionSystem C B)) C
        (pairElements (functionSystem C A) (functionSystem C B)
          (approxMap_toElement C A f) (approxMap_toElement C B g))
        x) =
      (pairMap A B f g).toElement x := by
  let P := productSystem (functionSystem C A) (functionSystem C B)
  let fg := pairElements (functionSystem C A) (functionSystem C B)
      (approxMap_toElement C A f) (approxMap_toElement C B g)
  have hfst_arg :
      (pairMap (functionSystem C A) C
          (comp (fstMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
          (sndMap P C)).toElement
        (pairElements P C fg x) =
      pairElements (functionSystem C A) C (approxMap_toElement C A f) x := by
    refine element_eq_of_fst_snd (functionSystem C A) C _ _ ?_ ?_
    · have hL :
          (fstMap (functionSystem C A) C).toElement
            ((pairMap (functionSystem C A) C
                (comp (fstMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
                (sndMap P C)).toElement
              (pairElements P C fg x)) =
          approxMap_toElement C A f := by
        rw [← comp_toElement, comp_fstMap_pairMap, comp_toElement, fstMap_pairElements,
          fstMap_pairElements]
      exact hL.trans (fstMap_pairElements (functionSystem C A) C _ _).symm
    · have hL :
          (sndMap (functionSystem C A) C).toElement
            ((pairMap (functionSystem C A) C
                (comp (fstMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
                (sndMap P C)).toElement
              (pairElements P C fg x)) =
          x := by
        rw [← comp_toElement, comp_sndMap_pairMap, sndMap_pairElements]
      exact hL.trans (sndMap_pairElements (functionSystem C A) C _ _).symm
  have hsnd_arg :
      (pairMap (functionSystem C B) C
          (comp (sndMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
          (sndMap P C)).toElement
        (pairElements P C fg x) =
      pairElements (functionSystem C B) C (approxMap_toElement C B g) x := by
    refine element_eq_of_fst_snd (functionSystem C B) C _ _ ?_ ?_
    · have hL :
          (fstMap (functionSystem C B) C).toElement
            ((pairMap (functionSystem C B) C
                (comp (sndMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
                (sndMap P C)).toElement
              (pairElements P C fg x)) =
          approxMap_toElement C B g := by
        rw [← comp_toElement, comp_fstMap_pairMap, comp_toElement, fstMap_pairElements,
          sndMap_pairElements]
      exact hL.trans (fstMap_pairElements (functionSystem C B) C _ _).symm
    · have hL :
          (sndMap (functionSystem C B) C).toElement
            ((pairMap (functionSystem C B) C
                (comp (sndMap (functionSystem C A) (functionSystem C B)) (fstMap P C))
                (sndMap P C)).toElement
              (pairElements P C fg x)) =
          x := by
        rw [← comp_toElement, comp_sndMap_pairMap, sndMap_pairElements]
      exact hL.trans (sndMap_pairElements (functionSystem C B) C _ _).symm
  refine element_eq_of_fst_snd A B _ _ ?_ ?_
  · have L :
        (fstMap A B).toElement
          ((pairOpUncurry A B C).toElement (pairElements P C fg x)) =
        f.toElement x := by
      simp only [pairOpUncurry]
      rw [← comp_toElement, comp_fstMap_pairMap, comp_toElement, hfst_arg,
        applyMap_toElement, element_toApproxMap_approxMap_toElement]
    have R :
        (fstMap A B).toElement ((pairMap A B f g).toElement x) = f.toElement x := by
      rw [← comp_toElement, comp_fstMap_pairMap]
    exact L.trans R.symm
  · have L :
        (sndMap A B).toElement
          ((pairOpUncurry A B C).toElement (pairElements P C fg x)) =
        g.toElement x := by
      simp only [pairOpUncurry]
      rw [← comp_toElement, comp_sndMap_pairMap, comp_toElement, hsnd_arg,
        applyMap_toElement, element_toApproxMap_approxMap_toElement]
    have R :
        (sndMap A B).toElement ((pairMap A B f g).toElement x) = g.toElement x := by
      rw [← comp_toElement, comp_sndMap_pairMap]
    exact L.trans R.symm
end Scott1982.InfoSys
